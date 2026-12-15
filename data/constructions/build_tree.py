"""Rebuild a large witness from its construction tree and blocks.csv.

Usage: python3 build_tree.py trees/k19-n176.json > k19-n176.g6
       python3 build_tree.py --check     (rebuilds every tree, compares SHA-256 with index.csv)

Tree nodes: {"L": name} block, {"C": node} complement, {"S": [nodes]} join,
{"P": [nodes]} disjoint union, {"T": adj, "kids": [nodes]} substitution into a
template whose vertex a is adjacent to b when bit b of adj[a] is set.
Vertices are numbered left to right through the children, so the output matches
the stored graph6 byte for byte.
"""
import csv, hashlib, json, lzma, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
BLOCKS = {r['name']: r['graph6'] for r in csv.DictReader(open(os.path.join(HERE, 'blocks.csv')))}

def g6_decode(s):
    b = [c - 63 for c in s.encode()]
    if b[0] == 63: n, i = (b[1] << 12) | (b[2] << 6) | b[3], 4
    else: n, i = b[0], 1
    bits = [(x >> (5 - j)) & 1 for x in b[i:] for j in range(6)]
    rows, t = [0] * n, 0
    for v in range(1, n):
        for u in range(v):
            if bits[t]: rows[u] |= 1 << v; rows[v] |= 1 << u
            t += 1
    return rows

def g6_encode(rows):
    n = len(rows)
    head = [n] if n < 63 else [63, n >> 12 & 63, n >> 6 & 63, n & 63]
    bits = [rows[u] >> v & 1 for v in range(1, n) for u in range(v)]
    bits += [0] * (-len(bits) % 6)
    body = [int(''.join(map(str, bits[i:i + 6])), 2) for i in range(0, len(bits), 6)]
    return bytes(x + 63 for x in head + body)

def build(t):
    if 'L' in t: return g6_decode(BLOCKS[t['L']])
    if 'C' in t:
        r0 = build(t['C']); full = (1 << len(r0)) - 1
        return [full & ~r & ~(1 << v) for v, r in enumerate(r0)]
    kind = 'T' if 'T' in t else ('S' if 'S' in t else 'P')
    kids = t['kids'] if kind == 'T' else t[kind]
    parts = [build(c) for c in kids]; m = len(parts)
    adj = t['T'] if kind == 'T' else [((1 << m) - 1) & ~(1 << a) if kind == 'S' else 0 for a in range(m)]
    offs = [0]
    for p in parts: offs.append(offs[-1] + len(p))
    blk = [((1 << len(p)) - 1) << offs[a] for a, p in enumerate(parts)]
    rows = []
    for a, p in enumerate(parts):
        ext = 0
        for b in range(m):
            if adj[a] >> b & 1: ext |= blk[b]
        rows += [(r << offs[a]) | ext for r in p]
    return rows

if __name__ == '__main__':
    if sys.argv[1:] == ['--check']:
        large = os.path.join(HERE, '..', 'witnesses', 'large')
        bad = 0
        for r in csv.DictReader(open(os.path.join(large, 'index.csv'))):
            name = r['file'].replace('.g6.xz', '')
            g6 = g6_encode(build(json.load(open(os.path.join(HERE, 'trees', name + '.json')))['tree'])) + b'\n'
            ok = hashlib.sha256(g6).hexdigest() == r['sha256'] == hashlib.sha256(lzma.open(os.path.join(large, r['file'])).read()).hexdigest()
            bad += not ok
            print(name, 'ok' if ok else 'MISMATCH')
        sys.exit(1 if bad else 0)
    sys.stdout.buffer.write(g6_encode(build(json.load(open(sys.argv[1]))['tree'])) + b'\n')
