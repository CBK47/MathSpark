// One-vertex extension clauses.  G on n <= 62 vertices with no regular induced subgraph of order >= K.
// Adding vertex v with neighbourhood N creates a regular (s+1)-set S+v (s >= K-1) iff, with a_u = deg_S(u):
// all a_u in {d-1, d}, N cap S = {u : a_u = d-1}, and |N cap S| = d.  For every such (S, d) print the
// forbidden pattern "S P" (hex masks, P = N cap S).  Enumerates all subsets of size >= K-1 by DFS.
// Usage: ext K PREFIXBITS PREFIX < g6   (vertices 0..PREFIXBITS-1 fixed to the bits of PREFIX; for sharding)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static int n, K; static u64 adj[64]; static int deg[64];
static long cnt;
static void leaf(u64 S) {
    int s = __builtin_popcountll(S); if (s < K - 1) return;
    int lo = 99, hi = -1;
    for (u64 T = S; T; T &= T - 1) { int u = __builtin_ctzll(T); if (deg[u] < lo) lo = deg[u]; if (deg[u] > hi) hi = deg[u]; if (hi - lo > 1) return; }
    for (int d = hi; d <= lo + 1; d++) {          // d with all a_u in {d-1, d}
        u64 P = 0; for (u64 T = S; T; T &= T - 1) { int u = __builtin_ctzll(T); if (deg[u] == d - 1) P |= 1ULL << u; }
        if (__builtin_popcountll(P) == d) { printf("%llx %llx\n", (unsigned long long)S, (unsigned long long)P); cnt++; }
    }
}
static void dfs(int v, u64 S) {
    if (v == n) { leaf(S); return; }
    if (__builtin_popcountll(S) + (n - v) < K - 1) return;
    dfs(v + 1, S);
    for (u64 T = S; T; T &= T - 1) { int u = __builtin_ctzll(T); if (adj[v] >> u & 1) { deg[u]++; } }
    deg[v] = __builtin_popcountll(adj[v] & S);
    dfs(v + 1, S | 1ULL << v);
    for (u64 T = S; T; T &= T - 1) { int u = __builtin_ctzll(T); if (adj[v] >> u & 1) deg[u]--; }
}
int main(int argc, char **argv) {
    K = atoi(argv[1]); int pb = atoi(argv[2]); long pre = atol(argv[3]); char line[8192];
    if (!fgets(line, sizeof line, stdin)) return 1;
    char *p = line; n = *p++ - 63; int bits = 0; unsigned cur = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        if (!bits) { cur = *p++ - 63; bits = 6; }
        bits--; if (cur >> bits & 1) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
    }
    // apply prefix: vertices 0..pb-1 in or out
    u64 S = 0;
    for (int v = 0; v < pb; v++) if (pre >> v & 1) {
        for (u64 T = S; T; T &= T - 1) { int u = __builtin_ctzll(T); if (adj[v] >> u & 1) deg[u]++; }
        deg[v] = __builtin_popcountll(adj[v] & S); S |= 1ULL << v;
    }
    dfs(pb, S);
    fprintf(stderr, "prefix %ld clauses %ld\n", pre, cnt);
}
