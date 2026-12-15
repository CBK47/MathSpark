/*
 * capbb: exact cap (order of the largest induced regular subgraph) of graphs on n <= 64 vertices.
 * Branch and bound per (size s, degree d), pruning test `ok` and branching heuristic taken from
 * lean/scripts/gencert.c. Sizes are tried from n downwards; the first feasible
 * (s, d) gives the cap. Existence of a regular s-set is not monotone in s, so no bisection.
 *
 *   capbb [-l LO] < graphs.g6      prints: n cap d mask(hex)   (cap search stops at LO)
 *   capbb -e N S D < graphs.g6     only decide whether an S-set with degree D exists (N unused)
 *   capbb -p < graph.g6            list all feasible nonempty (size, degree) pairs
 * ponytail: no symmetry breaking; fine to n ~ 60 for our graphs, add orbit pruning if it is not.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "../graph6.h"
#define PC __builtin_popcountll
static int n, S, D;
static uint64_t adj[64], ALL, found;
static long long nodes;

static inline uint64_t comp(int v) { return ALL & ~adj[v] & ~(1ull << v); }
static int ok(uint64_t inc, uint64_t avail) {
  if (PC(inc) > S || PC(avail) < S) return 0;
  for (uint64_t T = inc; T; T &= T - 1) {
    int v = __builtin_ctzll(T);
    if (PC(adj[v] & inc) > D || PC(adj[v] & avail) < D) return 0;
    if (PC(comp(v) & inc) + D + 1 > S || PC(comp(v) & avail) + D + 1 < S) return 0;
  }
  return 1;
}
static int choose(uint64_t inc, uint64_t und) {
  int best = -1, bs = 1 << 30;
  for (uint64_t T = inc; T; T &= T - 1) {
    int v = __builtin_ctzll(T);
    uint64_t a = adj[v] & und, b = comp(v) & und;
    int na = D - PC(adj[v] & inc), nb = S - 1 - D - PC(comp(v) & inc);
    if (a) { int sl = PC(a) - na, sc = (na == 0 || sl == 0) ? -1 : (sl < na ? sl : na);
             if (sc < bs) { bs = sc; best = __builtin_ctzll(a); } }
    if (b) { int sl = PC(b) - nb, sc = (nb == 0 || sl == 0) ? -1 : (sl < nb ? sl : nb);
             if (sc < bs) { bs = sc; best = __builtin_ctzll(b); } }
  }
  return best < 0 ? __builtin_ctzll(und) : best;
}
static int regular(uint64_t X) {
  for (uint64_t T = X; T; T &= T - 1) if (PC(adj[__builtin_ctzll(T)] & X) != D) return 0;
  return 1;
}
static int rec(uint64_t inc, uint64_t avail) {
  nodes++;
  if (!ok(inc, avail)) return 0;
  if (PC(inc) == S) { if (regular(inc)) { found = inc; return 1; } return 0; }
  if (PC(avail) == S) { if (regular(avail)) { found = avail; return 1; } return 0; }
  int v = choose(inc, avail & ~inc);
  uint64_t bit = 1ull << v;
  return rec(inc | bit, avail) || rec(inc, avail & ~bit);
}
static int exists(int s, int d) { S = s; D = d; return rec(0, ALL); }

int main(int argc, char **argv) {
  int lo = 1, es = -1, ed = -1, profile = 0;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-p")) profile = 1;
    else if (!strcmp(argv[i], "-l") && i + 1 < argc) lo = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-e") && i + 3 < argc) { i++; es = atoi(argv[++i]); ed = atoi(argv[++i]); }
    else { fprintf(stderr, "usage: capbb [-p | -l LO | -e N S D]\n"); return 1; }
  }
  static char line[8192];
  while (fgets(line, sizeof line, stdin)) {
    line[strcspn(line, "\r\n")] = 0;
    if (!line[0]) continue;
    n = read_graph6(line, adj);
    if (!n) { fprintf(stderr, "expected a graph6 graph on 1 to 64 vertices\n"); return 1; }
    ALL = n == 64 ? UINT64_MAX : (1ull << n) - 1;
    nodes = 0;
    if (profile) {
      for (int s = 1; s <= n; s++)
        for (int d = 0; d < s; d++)
          if (exists(s, d)) printf("%d %d\n", s, d);
      continue;
    }
    if (es >= 0) { int r = exists(es, ed); printf("%d %d %d %s %llx nodes=%lld\n", n, es, ed, r ? "YES" : "NO", r ? (unsigned long long)found : 0ull, nodes); fflush(stdout); continue; }
    int cap = 0, cd = -1; uint64_t cm = 0;
    for (int s = n; s >= lo && !cap; s--)
      for (int d = 0; d < s; d++) if (exists(s, d)) { cap = s; cd = d; cm = found; break; }
    printf("%d %d %d %llx nodes=%lld\n", n, cap, cd, (unsigned long long)cm, nodes);
    fflush(stdout);
  }
  return 0;
}
