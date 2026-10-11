"""GB10-only trust suite; run under nohup with affinity to at most four cores."""
import hashlib
import json
from pathlib import Path
import random
import re
import subprocess
import time

from regcheck_gpu import check, edges, graph6, save

OUT = Path('results/erdos82/MS-42')
CORE = Path('research/erdos82/MS-42/regcheck-gpu-core')
CPU = Path('research/erdos82/MS-42/regcheck-cpu')


def cpu_hist(text, n, k):
    assert f'visited={1 << n} ' in text and 'per-size==binomial:yes' in text
    assert 'mask-sum:ok' in text and '-> ok' in text
    assert 'per-subset pop/bs disagreements: 0' in text
    assert f'threshold k={k} method=both' in text
    hist = {}
    for s, d, a, b in re.findall(r's=\s*(\d+) d=\s*(\d+) : (\d+) \| (\d+)', text):
        assert a == b
        hist[f'{s},{d}'] = int(a)
    assert sum(hist.values()) == int(re.search(r'\[pop\].*?: (\d+)', text)[1])
    return hist, float(re.search(r'wall time: ([\d.]+) s', text)[1])


def encode(rows):
    bits = [(rows[u] >> v) & 1 for v in range(1, len(rows)) for u in range(v)]
    bits += [0] * (-len(bits) % 6)
    return chr(63 + len(rows)) + ''.join(chr(63 + sum(bits[i+j] << (5-j) for j in range(6)))
                                        for i in range(0, len(bits), 6))


def run(name, rows, k, reference=None, planted=False):
    path = OUT / 'inputs' / f'{name}.g6'
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(encode(rows) + '\n')
    checkpoint = OUT / f'{name}-gpu.json'
    gpu = check(rows, k, CORE, checkpoint)
    cpu_path = OUT / f'{name}-cpu.txt'
    if not cpu_path.exists():
        if reference and reference.name.endswith('-remote-regcheck.log'):
            print(f'{name}: waiting for MS-32 CPU/both reference (up to two hours)', flush=True)
            deadline = time.monotonic() + 7200
            while time.monotonic() < deadline:
                if reference.exists() and 'SUMMARY graphs=1' in reference.read_text():
                    break
                time.sleep(20)
            else:
                reference = None
        if reference and reference.exists():
            cpu_path.write_text(reference.read_text())
        else:
            print(f'{name}: fresh CPU/both n={len(rows)} k={k}', flush=True)
            result = subprocess.run([str(CPU), '-g', str(path), '-k', str(k), '-t', '4',
                                     '-M', 'both', '-x', '0'], capture_output=True, text=True, check=True)
            cpu_path.write_text(result.stdout)
    hist, seconds = cpu_hist(cpu_path.read_text(), len(rows), k)
    assert gpu['hist'] == hist, (name, gpu['hist'], hist)
    if planted:
        assert gpu['regular_ge_k'] > 0
    result = {'name': name, 'm': len(rows), 'k': k, 'input_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
              'histogram_match_both': True, 'regular': gpu['regular_ge_k'],
              'cpu_seconds': seconds, 'cpu_reference': str(reference) if reference else 'fresh-four-threads',
              'gpu_seconds': gpu['gpu_seconds'], 'gpu_wall_seconds': gpu['wall_seconds']}
    with (OUT / 'validation.jsonl').open('a') as log:
        log.write(json.dumps(result) + '\n')
    print(json.dumps(result), flush=True)
    return result


def self_check():
    # Tiny complete/empty graphs exercise every regular size and degree.
    for n in (1, 2, 7, 8, 9, 12):
        for full in (False, True):
            rows = [((1 << n) - 1) ^ (1 << u) if full else 0 for u in range(n)]
            assert graph6(encode(rows)) == rows
            run(f'tiny-{n}-{int(full)}', rows, 1, planted=True)
    # Check parser rejection at the trust boundary.
    for bad in ('', '~', 'A', 'A@', 'B', 'B???'):
        try:
            graph6(bad)
        except ValueError:
            continue
        raise AssertionError(f'invalid graph6 accepted: {bad!r}')
    # Interrupt after a completed chunk, resume, and compare a clean traversal.
    rows = graph6(Path('results/erdos82/g7_witness_30v.g6').read_text().strip())
    target = OUT / 'resume.json'
    target.unlink(missing_ok=True)
    proc = subprocess.Popen(['.venv/bin/python', 'research/erdos82/MS-42/regcheck_gpu.py',
                             '-g', 'results/erdos82/g7_witness_30v.g6', '-k', '6',
                             '--chunk-bits', '24', '--checkpoint', str(target)],
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                            start_new_session=True)
    import os
    import signal
    deadline = time.monotonic() + 30
    while not target.exists() and time.monotonic() < deadline:
        time.sleep(.01)
    os.killpg(proc.pid, signal.SIGKILL)
    proc.wait()
    assert target.exists()
    partial = json.loads(target.read_text())['next_chunk']
    assert 0 < partial < 64, partial
    resumed = check(rows, 6, CORE, target, 24)
    clean = check(rows, 6, CORE, OUT / 'resume-clean.json')
    assert resumed['hist'] == clean['hist'] and resumed['visited'] == clean['visited']
    try:
        check(rows, 7, CORE, target, 24)
    except ValueError:
        pass
    else:
        raise AssertionError('wrong-threshold checkpoint accepted')
    print(f'resume/identity controls PASS after {partial} chunks', flush=True)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    self_check()
    rng = random.Random(42)
    for n in range(20, 35):
        rows = [0] * n
        for v in range(1, n):
            for u in range(v):
                if rng.random() < .5:
                    rows[u] |= 1 << v
                    rows[v] |= 1 << u
        run(f'random-{n}', rows, 6)
        if n in (20, 27, 34):
            planted = rows.copy()
            # Force a K10 without changing its external edges.
            for u in range(10):
                planted[u] |= ((1 << 10) - 1) ^ (1 << u)
            run(f'planted-{n}', planted, 10, planted=True)
    for path in sorted(Path('results/erdos82/MS-31').glob('g7-30v-*.g6')):
        rows = graph6(path.read_text().strip())
        result = run(path.stem, rows, 6)
        assert result['regular'] > 0
        assert not any(int(s.split(',')[0]) >= 7 for s in json.loads((OUT / f'{path.stem}-gpu.json').read_text())['hist'])
        # Independently run the published threshold too.
        gpu = check(rows, 7, CORE, OUT / f'{path.stem}-k7-gpu.json')
        assert gpu['regular_ge_k'] == 0
    witnesses = [(Path(f'results/erdos82/g7_witness_30v.g6'), 7, None),
                 (Path(f'results/erdos82/g8_witness_35v.g6'), 8, None),
                 (Path(f'results/erdos82/g8_witness_36v.g6'), 8, None)]
    witnesses += [(Path(f'results/erdos82/MS-32/k9-m{n}.g6'), 9,
                   Path(f'research/erdos82/MS-42/references/k9-m{n}-regcheck.txt')) for n in range(37, 41)]
    witnesses += [(Path('results/erdos82/MS-32/k10-m41.g6'), 10,
                   Path('research/erdos82/MS-42/references/k10-m41-regcheck.txt'))]
    # Snapshot the m42 search result while MS-32's existing CPU check continues.
    ledger = Path('results/erdos82/MS-32/k10-m42-remote-forge.log')
    certificates = [json.loads(line)['certificate'] for line in ledger.read_text().splitlines()
                    if line.startswith('{') and '"certificate"' in line and json.loads(line).get('value') == 0]
    assert certificates, 'required m42 witness is missing from the MS-32 ledger'
    if certificates:
        cert = certificates[-1]
        path = OUT / 'inputs' / 'k10-m42.edges'
        path.write_text(f'{cert["m"]} {len(cert["edges"])}\n' + ''.join(f'{u} {v}\n' for u, v in cert['edges']))
        rows = edges(path)
        gpath = OUT / 'inputs' / 'k10-m42.g6'
        gpath.write_text(encode(rows) + '\n')
        witnesses.append((gpath, 10, Path('results/erdos82/MS-32/k10-m42-remote-regcheck.log')))
    for path, k, ref in witnesses:
        rows = graph6(path.read_text().strip())
        name = path.stem
        result = run(name, rows, k - 1, ref)
        assert result['regular'] > 0
        control = json.loads((OUT / f'{name}-gpu.json').read_text())
        assert not any(int(s.split(',')[0]) >= k for s in control['hist'])
        gpu = check(rows, k, CORE, OUT / f'{name}-k{k}-gpu.json')
        assert gpu['regular_ge_k'] == 0
    save(OUT / 'trust.json', {'status': 'PASS', 'completed': time.time(),
                             'note': 'GPU/CPU both histograms agree at k-1; GPU k verified separately.'})
    print('TRUST SUITE PASS', flush=True)
    subprocess.run(['.venv/bin/python', 'research/erdos82/MS-42/finish.py'], check=True)


if __name__ == '__main__':
    main()
