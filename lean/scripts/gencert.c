/*
 * gencert: write the Lean proof files for one witness graph.
 *
 *   gencert NAME K GRAPH6 LEAFMAX NFILES OUTDIR
 *
 * For every size s (K <= s <= n) and degree d < s it runs the same branch-and-bound search
 * as MathSparkLean/Gen/Checker.lean (identical pruning test `ok`), choosing branching vertices
 * with a heuristic. Subtrees of at most LEAFMAX nodes become leaf theorems checked by the
 * Lean kernel (`safe_of_cert`) from a certificate listing the branching vertices; larger
 * subtrees are split with `safe_split'`. Leaves go to OUTDIR/L<i>.lean (NFILES files,
 * balanced by node count), the tree and the final theorem to OUTDIR/Tree.lean.
 * Nothing here is trusted: a wrong certificate only makes the Lean build fail.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define PC __builtin_popcountll
static int n, K, S, D, LEAFMAX, NF;
static uint64_t adj[64], ALL;
static const char *NAME;
static FILE **leaf; static long long *leafLoad; static FILE *tree;
static long long thm = 0, nleaf = 0, nint = 0;

static void parse(const char *s) {
  n = s[0] - 63; int b = 6, c = 0; const char *p = s + 1;
  for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
    if (b == 6) { c = *p++ - 63; b = 0; }
    if ((c >> (5 - b++)) & 1) { adj[i] |= 1ull << j; adj[j] |= 1ull << i; }
  }
}
static uint64_t comp(int v) { return ALL & ~adj[v] & ~(1ull << v); }

/* Must agree exactly with `ok` in Checker.lean. */
static int ok(uint64_t inc, uint64_t avail) {
  if (PC(inc) > S || PC(avail) < S) return 0;
  for (uint64_t T = inc; T; T &= T - 1) {
    int v = __builtin_ctzll(T);
    if (PC(adj[v] & inc) > D || PC(adj[v] & avail) < D) return 0;
    if (PC(comp(v) & inc) + D + 1 > S || PC(comp(v) & avail) + D + 1 < S) return 0;
  }
  return 1;
}
/* Heuristic only: the tightest constraint among included vertices. */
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
static long long count(uint64_t inc, uint64_t avail, long long cap) {
  if (!ok(inc, avail)) return 1;
  uint64_t und = avail & ~inc;
  if (!und) { fprintf(stderr, "FOUND a regular set: s=%d d=%d\n", S, D); exit(2); }
  int u = choose(inc, und);
  long long a = count(inc | (1ull << u), avail, cap);
  if (a > cap) return a;
  return 1 + a + count(inc, avail & ~(1ull << u), cap - a);
}
/* Certificate: branching vertices in preorder, 6 bits each, first one least significant. */
static unsigned char *cb; static long long cbits;   /* cb holds LEAFMAX*6 bits, zeroed per leaf */
static void push6(int u) {
  for (int i = 0; i < 6; i++, cbits++) if ((u >> i) & 1) cb[cbits / 8] |= 1 << (cbits % 8);
}
static void cert(uint64_t inc, uint64_t avail) {
  if (!ok(inc, avail)) return;
  uint64_t und = avail & ~inc;
  int u = choose(inc, und);
  push6(u);
  cert(inc | (1ull << u), avail);
  cert(inc, avail & ~(1ull << u));
}
static void printcert(FILE *f) {
  long long nb = (cbits + 3) / 4; int started = 0;
  if (nb == 0) { fprintf(f, "0"); return; }
  fprintf(f, "0x");
  for (long long i = nb - 1; i >= 0; i--) {
    int nib = 0;
    for (int j = 0; j < 4; j++) { long long bit = 4 * i + j; if (bit < cbits && (cb[bit / 8] >> (bit % 8) & 1)) nib |= 1 << j; }
    if (nib || started || i == 0) { fprintf(f, "%x", nib); started = 1; }
  }
}
static long long emit(uint64_t inc, uint64_t avail) {
  long long id = thm++;
  long long sz = count(inc, avail, LEAFMAX);
  if (sz <= LEAFMAX) {
    int fi = 0; for (int i = 1; i < NF; i++) if (leafLoad[i] < leafLoad[fi]) fi = i;
    leafLoad[fi] += sz; nleaf++;
    cbits = 0; memset(cb, 0, LEAFMAX + 16);
    cert(inc, avail);
    fprintf(leaf[fi], "theorem t%lld : Safe %d Witness.%s %d %d %llu %llu :=\n  safe_of_cert rows %d %llu %llu ",
            id, n, NAME, S, D, (unsigned long long)inc, (unsigned long long)avail, n + 1,
            (unsigned long long)inc, (unsigned long long)avail);
    printcert(leaf[fi]);
    fprintf(leaf[fi], " (by decide +kernel)\n\n");
    return id;
  }
  uint64_t und = avail & ~inc; int u = choose(inc, und);
  uint64_t i1 = inc | (1ull << u), a0 = avail ^ (1ull << u);
  long long c1 = emit(i1, avail), c0 = emit(inc, a0);
  nint++;
  fprintf(tree, "theorem t%lld : Safe %d Witness.%s %d %d %llu %llu :=\n  safe_split' %d %llu %llu rfl rfl t%lld t%lld\n\n",
          id, n, NAME, S, D, (unsigned long long)inc, (unsigned long long)avail, u,
          (unsigned long long)i1, (unsigned long long)a0, c1, c0);
  return id;
}
int main(int argc, char **argv) {
  if (argc != 7) { fprintf(stderr, "usage: gencert NAME K GRAPH6 LEAFMAX NFILES OUTDIR\n"); return 1; }
  NAME = argv[1]; K = atoi(argv[2]); parse(argv[3]); LEAFMAX = atoi(argv[4]); NF = atoi(argv[5]);
  const char *dir = argv[6]; char path[1024];
  ALL = (n == 64) ? ~0ull : ((1ull << n) - 1);
  cb = calloc(LEAFMAX + 16, 1);
  const char *mod = "MathSpark.Gen.W";
  leaf = calloc(NF, sizeof *leaf); leafLoad = calloc(NF, sizeof *leafLoad);
  for (int i = 0; i < NF; i++) {
    snprintf(path, sizeof path, "%s/L%02d.lean", dir, i); leaf[i] = fopen(path, "w");
    fprintf(leaf[i], "import MathSparkLean.Gen.W.%s.Rows\n\n/-! Leaf checks for `%s`, generated by `scripts/gencert.c`. Do not edit. -/\n\n"
            "namespace %s.%s\nopen MathSpark.Gen\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n", NAME, NAME, mod, NAME);
  }
  snprintf(path, sizeof path, "%s/Tree.lean", dir); tree = fopen(path, "w");
  fprintf(tree, "import MathSparkLean.Gen.Final\n");
  for (int i = 0; i < NF; i++) fprintf(tree, "import MathSparkLean.Gen.W.%s.L%02d\n", NAME, i);
  fprintf(tree, "\n/-! Search tree and final theorem for `%s`, generated by `scripts/gencert.c`. Do not edit. -/\n\n"
          "namespace %s.%s\nopen MathSpark.Gen\n\n", NAME, mod, NAME);
  long long total = 0;
  for (S = K; S <= n; S++) {
    for (D = 0; D < S; D++) {
      total += count(0, ALL, 1ll << 62);
      long long r = emit(0, ALL);
      fprintf(tree, "theorem root_%d_%d : Safe %d Witness.%s %d %d 0 (2 ^ %d - 1) := by\n"
              "  rw [show (2 : ℕ) ^ %d - 1 = %llu by norm_num]; exact t%lld\n\n",
              S, D, n, NAME, S, D, n, n, (unsigned long long)ALL, r);
    }
    fprintf(tree, "theorem size_%d : ∀ d < %d, Safe %d Witness.%s %d d 0 (2 ^ %d - 1) := by\n"
            "  intro d hd; interval_cases d\n", S, S, n, NAME, S, n);
    for (D = 0; D < S; D++) fprintf(tree, "  · exact root_%d_%d\n", S, D);
    fprintf(tree, "\n");
  }
  fprintf(tree, "theorem allSafe : ∀ s, %d ≤ s → s ≤ %d → ∀ d < s, Safe %d Witness.%s s d 0 (2 ^ %d - 1) := by\n"
          "  intro s h1 h2; interval_cases s\n", K, n, n, NAME, n);
  for (S = K; S <= n; S++) fprintf(tree, "  · exact size_%d\n", S);
  fprintf(tree, "\n/-- No induced regular subgraph on %d or more vertices, so G(%d) ≥ %d. -/\n"
          "theorem bound (m : ℕ) (h : ErdosProp %d m) : %d ≤ m :=\n"
          "  erdosProp_le_of_safe rows (by norm_num) allSafe m h\n\nend %s.%s\n",
          K, K, n + 1, K, n + 1, mod, NAME);
  for (int i = 0; i < NF; i++) { fprintf(leaf[i], "end %s.%s\n", mod, NAME); fclose(leaf[i]); }
  fclose(tree);
  long long mx = 0; for (int i = 0; i < NF; i++) if (leafLoad[i] > mx) mx = leafLoad[i];
  fprintf(stderr, "%s: n=%d k=%d nodes=%lld leaves=%lld splits=%lld max-file-load=%lld\n",
          NAME, n, K, total, nleaf, nint, mx);
  return 0;
}
