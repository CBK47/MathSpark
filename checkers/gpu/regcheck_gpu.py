#!/usr/bin/env python3
"""Exhaustive CUDA checker. Exit: 0 witness, 1 forbidden subset, 2 input, 3 integrity/CUDA.

Checkpoints bind graph, threshold, executable and chunk geometry; completed chunks
are written atomically. A resumed result includes only completed, disjoint chunks.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import time

MASK = (1 << 64) - 1


def graph6(line):
    if line.startswith('>>graph6<<'):
        line = line[10:]
    data = [ord(c) - 63 for c in line]
    if not data or not all(0 <= c <= 63 for c in data) or not 1 <= data[0] <= 62:
        raise ValueError('graph6 requires 1..62 vertices')
    n = data[0]
    length = (n * (n - 1) // 2 + 5) // 6
    if len(data) != length + 1:
        raise ValueError('incorrect graph6 length')
    rows = [0] * n
    b = 0
    for v in range(1, n):
        for u in range(v):
            if data[1 + b // 6] & (1 << (5 - b % 6)):
                rows[u] |= 1 << v
                rows[v] |= 1 << u
            b += 1
    if b % 6 and data[-1] & ((1 << (6 - b % 6)) - 1):
        raise ValueError('nonzero graph6 padding')
    return rows


def edges(path):
    data = list(map(int, Path(path).read_text().split()))
    if len(data) < 2:
        raise ValueError('missing edge header')
    n, count = data[:2]
    if not 1 <= n <= 62 or count < 0 or len(data) != 2 + 2 * count:
        raise ValueError('incorrect edge header/count')
    rows = [0] * n
    for u, v in zip(data[2::2], data[3::2]):
        if not (0 <= u < n and 0 <= v < n) or u == v or rows[u] & (1 << v):
            raise ValueError('invalid or duplicate edge')
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return rows


def checksum(state):
    payload = {key: value for key, value in state.items() if key != 'checksum'}
    return hashlib.sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()


def save(path, state):
    state['checksum'] = checksum(state)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(state, sort_keys=True) + '\n')
    temp.replace(path)


def check(rows, k, core, checkpoint, bits=30):
    n, total = len(rows), 1 << len(rows)
    identity = {'rows': rows, 'k': k, 'bits': bits,
                'core_sha256': hashlib.sha256(core.read_bytes()).hexdigest()}
    state = {'identity': identity, 'next_chunk': 0, 'visited': [0] * (n + 1),
             'hist': {}, 'sum': 0, 'gpu_seconds': 0, 'wall_seconds': 0}
    if checkpoint.exists():
        state = json.loads(checkpoint.read_text())
        if state.get('checksum') != checksum(state):
            raise RuntimeError('checkpoint checksum corrupt or missing')
        if state['identity'] != identity:
            raise ValueError('checkpoint identity mismatch')
    chunk = 1 << bits
    nchunks = (total + chunk - 1) // chunk
    if not 0 <= state['next_chunk'] <= nchunks:
        raise ValueError('invalid checkpoint chunk index')
    expected_end = min(state['next_chunk'] * chunk, total)
    if (len(state['visited']) != n + 1 or sum(state['visited']) != expected_end
            or state['sum'] != expected_end * (expected_end - 1) // 2 & MASK):
        raise RuntimeError('checkpoint coverage corrupt')
    started = time.monotonic()
    previous = started
    with subprocess.Popen([str(core.resolve()), str(n), str(k), str(bits), str(state['next_chunk'])],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        try:
            proc.stdin.write(' '.join(map(str, rows)) + '\n')
            proc.stdin.close()
            for line in proc.stdout:
                try:
                    result = json.loads(line)
                except ValueError as error:
                    raise RuntimeError('malformed CUDA output') from error
                if result['chunk'] != state['next_chunk']:
                    raise RuntimeError('noncontiguous GPU chunk')
                start = result['chunk'] * chunk
                end = min(start + chunk, total)
                if (len(result['visited']) != n + 1 or sum(result['visited']) != end - start
                        or result['sum'] != (end * (end - 1) - start * (start - 1)) // 2 & MASK):
                    raise RuntimeError('GPU chunk coverage failed')
                for s, count in enumerate(result['visited']):
                    state['visited'][s] += count
                for s, d, count in result['hist']:
                    if not k <= s <= n or not 0 <= d < s or count < 1:
                        raise RuntimeError('invalid histogram row')
                    key = f'{s},{d}'
                    state['hist'][key] = state['hist'].get(key, 0) + count
                state['sum'] = (state['sum'] + result['sum']) & MASK
                state['gpu_seconds'] += result['seconds']
                now = time.monotonic()
                state['wall_seconds'] += now - previous
                previous = now
                state['next_chunk'] += 1
                save(checkpoint, state)
                if state['next_chunk'] % 64 == 0 or end == total:
                    print(f'{checkpoint.name}: {end}/{total} masks; GPU {state["gpu_seconds"]:.3f}s', file=sys.stderr, flush=True)
            if proc.wait() != 0:
                raise RuntimeError('CUDA core failed')
        except BaseException:
            if proc.poll() is None:
                proc.kill()
            proc.wait()
            raise
    if state['next_chunk'] != nchunks:
        raise RuntimeError('incomplete GPU coverage')
    if state['visited'] != [math.comb(n, s) for s in range(n + 1)]:
        raise RuntimeError('per-size coverage differs from binomial')
    regular = sum(state['hist'].values())
    if any(sum(c for key, c in state['hist'].items() if int(key.split(',')[0]) == s)
           > state['visited'][s] for s in range(n + 1)):
        raise RuntimeError('histogram exceeds coverage')
    state.update(integrity='ok', visited_total=total, regular_ge_k=regular,
                 max_regular_size=max((int(key.split(',')[0]) for key in state['hist']), default=-1))
    save(checkpoint, state)
    return state


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('-g', type=Path)
    source.add_argument('-e', type=Path)
    parser.add_argument('-k', type=int, required=True)
    parser.add_argument('--core', type=Path, default=Path(__file__).with_name('regcheck-gpu-core'))
    parser.add_argument('--checkpoint', type=Path, required=True)
    parser.add_argument('--chunk-bits', type=int, default=30)
    args = parser.parse_args()
    if not 1 <= args.k <= 63 or not 8 <= args.chunk_bits <= 32:
        parser.error('k requires 1..63; chunk-bits requires 8..32')
    try:
        graphs = [edges(args.e)] if args.e else [graph6(line.strip()) for line in
                  (sys.stdin.read() if str(args.g) == '-' else args.g.read_text()).splitlines() if line.strip()]
        if not graphs:
            raise ValueError('no graphs')
        code = 0
        for i, rows in enumerate(graphs):
            path = args.checkpoint if len(graphs) == 1 else args.checkpoint.with_name(args.checkpoint.name + f'.{i}')
            result = check(rows, args.k, args.core, path, args.chunk_bits)
            print(json.dumps(result, sort_keys=True), flush=True)
            code |= bool(result['regular_ge_k'])
        return int(code)
    except (ValueError, OSError) as error:
        print(error, file=sys.stderr)
        return 2
    except (RuntimeError, KeyError, TypeError) as error:
        print(error, file=sys.stderr)
        return 3


if __name__ == '__main__':
    sys.exit(main())
