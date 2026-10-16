"""Erdos #82 (Erdos-Fajtlowicz-Staton): G(k) is the least m such that every graph on m
vertices has an induced regular subgraph on at least k vertices (N_{>=k} in Dyson-McKay,
arXiv 2604.08215). A graph on m vertices with NO induced regular subgraph on >= k vertices
proves G(k) > m. Known: G(5) = 17, G(6) >= 21, G(7) >= 30; nothing published for G(8)
beyond the trivial G(8) >= G(7) >= 30.

search  Parallel tempering over graphs on m vertices: one chain per thread, move = flip one
        vertex pair, cost = number of regular induced subgraphs on >= k vertices (capped).
        Flipping uv only changes subgraphs containing both u and v, so the delta is
        count(S contains u,v | after) - count(S contains u,v | before), each a constraint-
        propagating DFS per degree r: an included vertex must end with exactly r neighbours
        in S, which forces/forbids undecided neighbours (r-core style pruning).
verify  Different algorithm: walks ALL 2^m vertex subsets in Gray-code order keeping the
        induced degrees as 6 bit-sliced counters, so each subset costs ~30 word ops; a
        subset of size >= k is regular iff every member's degree equals the lowest member's.
        Runtime is ~2^m * const, so it is timed on a sample and refused (False + note on
        stderr) when it would exceed verify_cap_s on 20 cores.

Graphs up to 62 vertices use compiled int64 rows; 63..128 use compiled two-uint64 rows.
The Python big-int fallback remains a test/benchmark oracle. Wide candidates require separate independent verification.
"""
import json
import sys
import time
from math import exp

import numpy as np
from numba import get_num_threads, njit, prange

PARAMS = dict(k=8, m=30,
              init="random",       # random | lex (lexicographic product of paths/cycles, padded)
              start="",            # "m0:hex" upper-triangle seed graph (e.g. a smaller witness);
                                   # chains start from it plus random extra vertices
              chains=0,            # parallel tempering replicas, 0 = numba thread count
              t_lo=0.3, t_hi=4.0,  # temperature ladder (cost units = regular subgraphs)
              cap=20_000,          # count cap per enumeration, keeps bad states cheap
              stall=200,           # batches without a new chain-best before that chain restarts
              steps=0,             # flips per chain per batch; 0 = adapt to wall time (not
                                   # reproducible), N > 0 = fixed, so a seed replays exactly
              vertex_prob=0.0,     # probability of deleting/re-adding a vertex with random edges
              verify_cap_s=1800,   # refuse exact verification estimated longer than this on 20 cores
              seed=0)


# ----------------------------------------------------------------------------- numba core

@njit(cache=True, inline="always")
def popcount(x):
    x = x - ((x >> 1) & 0x5555555555555555)
    x = (x & 0x3333333333333333) + ((x >> 2) & 0x3333333333333333)
    x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0F
    x += x >> 8
    x += x >> 16
    x += x >> 32
    return x & 0x7F


@njit(cache=True)
def count_reg(adj, S, U, s, r, cap, stack, witness=None, count_bits=popcount):
    """# of r-regular induced subgraphs T on exactly s vertices with S <= T <= S|U (stops at
    cap). Fixing s as well as r makes the pruning self-complementary: each member of T has
    exactly r neighbours and exactly q = s-1-r non-neighbours in T, so sparse and dense
    cases both propagate. Iterative DFS; `stack` is scratch (n+2, 2) int64 (recursion +
    numba cache is fragile). Optional `witness` receives the last subset found."""
    q = s - 1 - r
    total = 0
    stack[0, 0], stack[0, 1], sp = S, U, 1
    while sp:
        sp -= 1
        S, U = stack[sp, 0], stack[sp, 1]
        dead = False
        while True:
            changed = False
            SU = S | U
            nS, nSU = count_bits(S), count_bits(SU)
            if nS > s or nSU < s:
                dead = True
                break
            if nS == s:
                U = 0
                SU = S
                nSU = nS
            X = S
            while X:
                b = X & -X
                X ^= b
                a = adj[count_bits(b - 1)]
                dS = count_bits(a & S)
                dSU = count_bits(a & SU)
                # neighbours: dS <= r <= dSU; non-neighbours: nS-1-dS <= q <= nSU-1-dSU
                if dS > r or dSU < r or nS - 1 - dS > q or nSU - 1 - dSU < q:
                    dead = True
                    break
                au = a & U
                if au:
                    if dS == r:                  # saturated: undecided neighbours are out
                        U &= ~au
                        changed = True
                    elif dSU == r:               # needs them all: undecided neighbours are in
                        S |= au
                        U &= ~au
                        changed = True
                nu = U & ~a
                if nu:
                    if nS - 1 - dS == q:         # same two rules for non-neighbours
                        U &= ~nu
                        changed = True
                    elif nSU - 1 - dSU == q:
                        S |= nu
                        U &= ~nu
                        changed = True
                if changed:
                    break                        # counts are stale: restart the pass
            if dead:
                break
            if changed:
                continue
            Y = U
            while Y:
                b = Y & -Y
                Y ^= b
                a = adj[count_bits(b - 1)]
                d1, d2 = count_bits(a & S), count_bits(a & SU)
                if d1 > r or d2 < r or nS - d1 > q or nSU - 1 - d2 < q:
                    U &= ~b
                    changed = True
            if not changed:
                break
        if dead:
            continue
        if U == 0:
            if count_bits(S) == s:               # last pass checked dS == r for all of S
                if witness is not None:
                    witness[0] = S
                total += 1
                if total >= cap:
                    return total
            continue
        # fail-first: the member of S whose neighbour (or non-neighbour) quota has the
        # fewest undecided candidates left; branch on one of those candidates
        best, bc = U & -U, 1 << 30
        X = S
        while X:
            b = X & -X
            X ^= b
            a = adj[count_bits(b - 1)]
            for cand in (U & a, U & ~a):
                c = count_bits(cand)
                if 0 < c < bc:
                    best, bc = cand & -cand, c
        U ^= best
        stack[sp, 0], stack[sp, 1] = S, U
        stack[sp + 1, 0], stack[sp + 1, 1] = S | best, U
        sp += 2
    return total


@njit(cache=True)
def count_with(adj, n, S, k, cap, counter=count_reg, dtype=np.int64):
    """Regular induced subgraphs on >= k vertices that contain the vertex set S."""
    full = (1 << n) - 1
    stack = np.empty((n + 2, 2), dtype)
    total = 0
    for s in range(k, n + 1):
        for r in range(s):
            if (r * s) & 1 == 0:                 # handshake: r*s must be even
                total += counter(adj, S, full & ~S, s, r, cap - total, stack)
                if total >= cap:
                    return total
    return total


@njit(cache=True, inline="always")
def rnd(st, c):
    x = st[c] * 6364136223846793005 + 1442695040888963407   # int64 LCG, wraps
    st[c] = x
    return ((x >> 11) & ((1 << 53) - 1)) / 9007199254740992.0


@njit(cache=True)
def replace_vertex(adj, u, row):
    """Re-add u with the supplied neighbours, preserving the graph on all other vertices."""
    row &= ((1 << len(adj)) - 1) & ~(1 << u)
    adj[u] = row
    for v in range(len(adj)):
        adj[v] &= ~(1 << u)
        if row & (1 << v):
            adj[v] |= 1 << u


@njit(cache=True, inline="always")
def _run_chains(adjs, costs, temps, rng, best_costs, best_adjs, n, k, cap, steps, vertex_prob=0.0, counter=count_with, replace=replace_vertex):
    for c in prange(adjs.shape[0]):
        adj = adjs[c]
        cost = costs[c]
        for _ in range(steps):
            u = int(rnd(rng, c) * n)
            vertex_move = vertex_prob > 0 and rnd(rng, c) < vertex_prob
            if vertex_move:
                old_row = adj[u]
                row = 0
                for v in range(n):
                    if v != u and rnd(rng, c) < 0.5:
                        row |= 1 << v
                # Full recount avoids subtracting capped incident-subgraph counts.
                cost = counter(adj, n, 0, k, cap)
                replace(adj, u, row)
                delta = counter(adj, n, 0, k, cap) - cost
            else:
                v = int(rnd(rng, c) * (n - 1))
                v += v >= u
                S = (1 << u) | (1 << v)
                before = counter(adj, n, S, k, cap)
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u
                delta = counter(adj, n, S, k, cap) - before
            if delta <= 0 or rnd(rng, c) < np.exp(-delta / temps[c]):
                cost += delta
                if cost < best_costs[c]:
                    # ponytail: deltas are exact only while pair counts stay under cap;
                    # a claimed new best is re-counted exactly before it is stored.
                    cost = counter(adj, n, 0, k, cap)
                    if cost < best_costs[c]:
                        best_costs[c] = cost
                        best_adjs[c, :] = adj
                    if cost == 0:
                        break
            else:
                if vertex_move:
                    replace(adj, u, old_row)
                else:
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u
        costs[c] = counter(adj, n, 0, k, cap)   # resync the running cost every batch


@njit(cache=True, parallel=True)
def run_chains(adjs, costs, temps, rng, best_costs, best_adjs, n, k, cap, steps, vertex_prob=0.0):
    _run_chains(adjs, costs, temps, rng, best_costs, best_adjs, n, k, cap, steps,
                vertex_prob, count_with, replace_vertex)


def _count_reg_big(adj, S, U, s, r, cap, stack):
    return count_reg.py_func(adj, S, U, s, r, cap, stack, count_bits=int.bit_count)


def count_with_big(adj, n, S, k, cap):
    """Same propagation as the compiled counter, with arbitrary-width Python integers."""
    return count_with.py_func(adj, n, S, k, cap, counter=_count_reg_big, dtype=object)


def run_chains_big(*args):
    # shortcut: serial Python fallback; use compiled multiword rows if profiling warrants it.
    return _run_chains.py_func(*args, counter=count_with_big, replace=replace_vertex.py_func)


# ----------------------------------------------------------------------------- verifier core

@njit(cache=True, inline="always")
def bs_add(P, M):
    for j in range(6):
        if M == 0:
            break
        t = P[j] & M
        P[j] ^= M
        M = t


@njit(cache=True, inline="always")
def bs_sub(P, M):
    for j in range(6):
        if M == 0:
            break
        t = ~P[j] & M
        P[j] ^= M
        M = t


@njit(cache=True, parallel=True)
def brute_count(adj, n, k, L, t_lo, t_hi):
    """For each high-bit prefix t in [t_lo, t_hi): enumerate all 2^L subsets of the low L
    vertices (Gray code) unioned with prefix t, count regular ones of size >= k."""
    out = np.zeros(t_hi - t_lo, np.int64)
    for ti in prange(t_hi - t_lo):
        hi = (t_lo + ti) << L
        P = np.zeros(6, np.int64)                 # P[j] bit v = bit j of deg_S(v)
        X = hi
        while X:
            b = X & -X
            X ^= b
            bs_add(P, adj[popcount(b - 1)])
        S = hi
        sz = popcount(hi)
        cnt = 0
        for i in range(1 << L):
            if i:
                w = popcount((i & -i) - 1)        # Gray code: toggle the lowest set bit of i
                bw = 1 << w
                if S & bw:
                    S ^= bw
                    sz -= 1
                    bs_sub(P, adj[w])
                else:
                    S |= bw
                    sz += 1
                    bs_add(P, adj[w])
            if sz >= k:
                p = popcount((S & -S) - 1)
                eq = -1
                for j in range(6):
                    eq &= P[j] if (P[j] >> p) & 1 else ~P[j]
                if S & ~eq == 0:
                    cnt += 1
        out[ti] = cnt
    return out


# ----------------------------------------------------------------------------- search

def rows_to_edges(adj):
    if getattr(adj, "ndim", 1) == 2:
        from .regular_wide import unpack
        adj = unpack(adj)
    n = len(adj)
    return [[u, v] for u in range(n) for v in range(u + 1, n) if (int(adj[u]) >> v) & 1]


def lex_product(A, B):
    """A[B]: (a,b) ~ (a',b') iff a~a', or a == a' and b~b'."""
    na, nb = len(A), len(B)
    E = set()
    for a in range(na):
        for a2 in range(na):
            for b in range(nb):
                for b2 in range(nb):
                    x, y = a * nb + b, a2 * nb + b2
                    if x < y and ((a2 in A[a]) or (a == a2 and b2 in B[b])):
                        E.add((x, y))
    return na * nb, E


def encode(adj):
    """Shell-safe 'm:hex' of the upper triangle (row-major), for --set start=..."""
    if getattr(adj, "ndim", 1) == 2:
        from .regular_wide import unpack
        adj = unpack(adj)
    n = len(adj)
    bits = "".join("1" if (int(adj[u]) >> v) & 1 else "0" for u in range(n) for v in range(u + 1, n))
    return f"{n}:{int('1' + bits, 2):x}"


def decode(code):
    m0, h = code.split(":")
    m0, bits = int(m0), bin(int(h, 16))[3:]
    pairs = [(u, v) for u in range(m0) for v in range(u + 1, m0)]
    assert len(bits) == len(pairs), "bad start code"
    return m0, {p for p, b in zip(pairs, bits) if b == "1"}


def init_graph(n, mode, rng, start=""):
    adj = np.zeros(n, object if n > 62 else np.int64)
    E = set()
    if start:
        # Seed vertices keep their labels 0..m0-1.
        base, E = decode(start)
        assert base <= n, "start graph larger than m"
    elif mode == "lex":
        # ponytail: one product of two small paths/cycles (P4[P4] is the G(5) > 16 witness),
        # padded with random vertices. Upgrade: Dyson-McKay heterogeneous random model.
        fams = [(f, s) for f in "PC" for s in range(3, 8)]
        pick = lambda f, s: [{(i - 1) % s, (i + 1) % s} if f == "C" else {i - 1, i + 1} & set(range(s))
                             for i in range(s)]
        opts = [(a, b) for a in fams for b in fams if a[1] * b[1] <= n]
        (fa, sa), (fb, sb) = opts[rng.integers(len(opts))] if opts else (("P", 1), ("P", 1))
        _, E = lex_product(pick(fa, sa), pick(fb, sb))
        base = sa * sb
    else:
        base = 0
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) in E or (v >= base and rng.random() < 0.5):
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    return adj


def search(params, budget_s, log):
    t0 = time.time()                              # budget includes JIT warm-up and init
    k, n = int(params["k"]), int(params["m"])
    assert 1 <= k <= n <= 128, "need 1 <= k <= m <= 128"
    if n > 62:
        from . import regular_wide as wide
        counter, evolve = wide.count_with, wide.run_chains
        dtype, empty = np.uint64, (np.uint64(0), np.uint64(0))
        initialise = lambda: wide.pack(init_graph(n, params["init"], rng, start))
    else:
        counter, evolve = count_with, run_chains
        dtype, empty = np.int64, 0
        initialise = lambda: init_graph(n, params["init"], rng, start)
    cap, stall = int(params["cap"]), int(params["stall"])
    vertex_prob = float(params.get("vertex_prob", 0))
    assert 0 <= vertex_prob <= 1, "vertex_prob must be in [0, 1]"
    rng = np.random.default_rng(params["seed"])
    C = int(params["chains"]) or get_num_threads()
    temps = np.geomspace(float(params["t_lo"]), float(params["t_hi"]), C) if C > 1 \
        else np.array([float(params["t_lo"])])
    start = str(params.get("start") or "")
    adjs = np.array([initialise() for _ in range(C)], dtype)
    costs = np.array([counter(a, n, empty, k, cap) for a in adjs], np.int64)
    best_costs, best_adjs = costs.copy(), adjs.copy()
    last_imp = np.zeros(C, np.int64)
    lrng = rng.integers(1, 2**62, C).astype(np.int64)

    deadline = t0 + budget_s
    gbest, gadj = int(best_costs.min()), best_adjs[best_costs.argmin()].copy()
    # 'improved' value = # regular induced subgraphs on >= k vertices left (0 = witness)
    log({"event": "improved", "value": gbest, "certificate": None, "note": "initial best cost"})
    if n > 62:
        log({"event": "checkpoint", "cost": gbest, "edges": rows_to_edges(gadj),
             "start_code": encode(gadj)})
    fixed = int(params.get("steps", 0))
    # start small: at m ~ 36-40 one step costs ~1 s per chain, so a big first batch overran
    # short budgets by 2-3x
    steps, iters, batch, restarts, last_log, per = fixed or 1, 0, 0, 0, t0, 0.0
    while True:
        c0 = time.time()
        if c0 + 1.5 * per * steps > deadline:
            break                                 # next batch would overrun the budget
        prev = best_costs.copy()
        evolve(adjs, costs, temps, lrng, best_costs, best_adjs, n, k, cap, steps, vertex_prob)
        dt = time.time() - c0
        per = dt / steps                          # seconds per step, predicts the next batch
        iters += steps * C
        batch += 1
        if not fixed and dt < 0.5:
            steps *= 2
        elif not fixed and dt > 2 and steps > 1:
            steps //= 2
        last_imp[best_costs < prev] = batch
        b = int(best_costs.argmin())
        if best_costs[b] < gbest:
            gbest, gadj = int(best_costs[b]), best_adjs[b].copy()
            log({"event": "improved", "value": gbest,
                 "certificate": {"m": n, "k": k, "edges": rows_to_edges(gadj)} if gbest == 0 else None})
            if n > 62:
                log({"event": "checkpoint", "cost": gbest, "edges": rows_to_edges(gadj),
                     "start_code": encode(gadj)})
        if gbest == 0:
            break
        for i in range(C - 1):                    # replica exchange between neighbouring temps
            a = (costs[i] - costs[i + 1]) * (1 / temps[i] - 1 / temps[i + 1])
            if a >= 0 or rng.random() < exp(a):
                adjs[[i, i + 1]] = adjs[[i + 1, i]]
                costs[[i, i + 1]] = costs[[i + 1, i]]
        for i in np.flatnonzero(batch - last_imp > stall):   # stuck chain: fresh start
            adjs[i] = initialise()
            costs[i] = best_costs[i] = counter(adjs[i], n, empty, k, cap)
            best_adjs[i] = adjs[i]
            last_imp[i] = batch
            restarts += 1
        now = time.time()
        if now - last_log >= 5:
            log({"event": "progress", "cost": int(costs.min()), "best": gbest,
                 "iters_per_s": round(iters / (now - t0), 1), "chains": C, "restarts": restarts})
            last_log = now
        if now >= deadline:
            break
    el = time.time() - t0
    if gbest == 0:
        cert = {"m": n, "k": k, "edges": rows_to_edges(gadj)}
        if n > 62:
            log({"event": "candidate", "start_code": encode(gadj),
                 "note": "Unverified wide-row candidate; no bound claimed."})
            return {"status": "candidate", "value": n, "certificate": cert,
                    "note": "Unverified wide-row candidate; requires independent verification."}
        log({"event": "verify_estimate", "core_s": round(verify_estimate(n, k), 1),
             "start_code": encode(gadj)})
        return {"status": "found", "value": n, "certificate": cert,
                "note": f"no induced regular subgraph on >= {k} of {n} vertices, so G({k}) > {n}; "
                        f"{iters} flips in {el:.0f}s, {C} chains, {restarts} restarts"}
    log({"event": "best", "cost": gbest, "edges": rows_to_edges(gadj), "start_code": encode(gadj)})
    return {"status": "timeout", "value": None, "certificate": None,
            "note": f"best graph still has {gbest} regular induced subgraphs on >= {k} vertices "
                    f"({iters} flips, {restarts} restarts; graph in 'best' event)"}


# ----------------------------------------------------------------------------- verifier

def _brute_setup(n):
    L = min(n, 24)
    return L, 1 << (n - L)


def verify_estimate(n, k):
    """Core-seconds for brute_count on n vertices, from timing one random-graph prefix chunk."""
    if n > 62:
        raise ValueError("wide-row exhaustive verifier unavailable")
    L, T = _brute_setup(n)
    g = np.random.default_rng(1)
    adj = np.zeros(n, np.int64)
    for u in range(n):
        for v in range(u + 1, n):
            if g.random() < 0.5:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    brute_count(adj, n, k, min(L, 12), 0, 1)     # compile / warm the cache
    t = time.time()
    brute_count(adj, n, k, min(L, 22), 0, 1)
    per = (time.time() - t) / (1 << min(L, 22))
    return per * (1 << n)


def verify(certificate, params=None):
    try:
        n, k = certificate["m"], certificate["k"]
        if type(n) is not int or type(k) is not int or not 1 <= k <= n <= 128:
            return False
        if params and (params.get("m", n), params.get("k", k)) != (n, k):
            return False
        adj = np.zeros(n, object if n > 62 else np.int64)
        for u, v in certificate["edges"]:
            if type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n) or u == v:
                return False
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    except (KeyError, TypeError, ValueError):
        return False
    if n > 62:
        print(json.dumps({"event": "verify_estimate", "subsets": 2 ** n,
                          "note": "wide-row exhaustive verifier unavailable; NOT verified"}),
              file=sys.stderr, flush=True)
        return False
    est = verify_estimate(n, k)
    cap = float((params or {}).get("verify_cap_s", PARAMS["verify_cap_s"]))
    msg = {"event": "verify_estimate", "core_s": round(est, 1), "wall_s_20_cores": round(est / 20, 1),
           "wall_s_here": round(est / get_num_threads(), 1), "subsets": 2 ** n}
    if est / 20 > cap:
        msg["note"] = f"exact verification would exceed {cap:.0f}s on 20 cores; NOT verified"
        print(json.dumps(msg), file=sys.stderr, flush=True)
        return False
    print(json.dumps(msg), file=sys.stderr, flush=True)
    L, T = _brute_setup(n)
    return int(brute_count(adj, n, k, L, 0, T).sum()) == 0
