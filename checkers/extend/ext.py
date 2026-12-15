"""Exact one-vertex extension test: does G (cap < K) extend by one vertex keeping cap < K?
Clauses from ./ext (sharded on PB prefix bits, run in parallel), solved with CaDiCaL (pysat).
Every solution is rechecked by ./prof on the extended graph (L = n+1 subsets of size <= K... see check()).
Usage: python3 ext.py FILE.g6 K [PB] [JOBS]   -> writes found/*.g6 for each extension found (up to 20)"""
import sys, subprocess, os
from concurrent.futures import ThreadPoolExecutor
from pysat.solvers import Cadical153
import networkx as nx
f, K = sys.argv[1], int(sys.argv[2]); PB = int(sys.argv[3]) if len(sys.argv) > 3 else 4; J = int(sys.argv[4]) if len(sys.argv) > 4 else 4
g6 = open(f, 'rb').read().split()[0]; n = g6[0] - 63
def shard(pre):
    r = subprocess.run(['nice', './ext', str(K), str(PB), str(pre)], input=g6 + b'\n', capture_output=True)
    return [tuple(int(x, 16) for x in l.split()) for l in r.stdout.decode().split('\n') if l]
with ThreadPoolExecutor(J) as ex: pats = set(p for c in ex.map(shard, range(1 << PB)) for p in c)
print(os.path.basename(f), 'n', n, 'K', K, 'patterns', len(pats), flush=True)
s = Cadical153()
for S, P in pats: s.add_clause([-(u + 1) if P >> u & 1 else (u + 1) for u in range(n) if S >> u & 1])
G = nx.from_graph6_bytes(g6); found = 0; os.makedirs('found', exist_ok=True)
while found < 20 and s.solve():
    m = s.get_model(); N = [u for u in range(n) if m[u] > 0]
    H = G.copy(); H.add_edges_from((n, u) for u in N); out = nx.to_graph6_bytes(H, header=False).strip()
    fn = f'found/{os.path.basename(f)}.ext{found}.g6'; open(fn, 'wb').write(out + b'\n'); found += 1
    print('EXTENSION', fn, 'N =', N, flush=True)
    s.add_clause([-(u + 1) if m[u] > 0 else (u + 1) for u in range(n)])
print('extensions found:', found, '(UNSAT: none)' if found == 0 else '', flush=True)
