/*
 * regcheck.c  --  checker "gamma" for Erdos problem #82 witnesses.
 *
 * Exhaustively enumerates ALL 2^m vertex subsets S of a graph on m <= 62
 * vertices, in binary-reflected Gray-code order (i -> i ^ (i>>1)), split into
 * chunks that pthreads grab dynamically.  For every subset with |S| >= k it
 * decides whether the induced subgraph G[S] is regular (all induced degrees
 * equal; empty and complete graphs count as regular: degree 0 / |S|-1).
 *
 * Two independent regularity tests are available:
 *   pop : "independent degree test per subset": for every u in S compute
 *         deg_S(u) = popcount(adj[u] & S) from scratch, early exit on mismatch.
 *   bs  : incremental bit-sliced degree counters maintained along the Gray
 *         code (one vertex flips per step; neighbours' counters are bumped
 *         by a ripple-carry add/sub on 6 bit-planes).  G[S] is d-regular iff
 *         every bit-plane restricted to S is all-0 or all-1.
 *   both: run both on every subset and count per-subset disagreements.
 *
 * Integrity checks: number of visited subsets per size == C(m,s); sum of all
 * visited masks (mod 2^64) == sum_{x<2^m} x; Gray state at end of every chunk
 * equals gray(i1-1); bit-plane counters re-derived from scratch at end of
 * every chunk.
 *
 * Input: -e file.edges  ("m E" then E lines "u v", 0-based)
 *        -g file.g6     (one or more graph6 lines; "-" = stdin)
 * Options: -k K (threshold, >=1)  -t T (threads)  -M pop|bs|both
 *          -x X (examples to print, default 10)  -q (one line per graph)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define MAXN 62
#define NB 6 /* bit-planes: degrees <= 61 < 64 */
#define MAXEX 64

typedef struct {
    uint64_t hist_pop[MAXN + 1][MAXN + 1];
    uint64_t hist_bs[MAXN + 1][MAXN + 1];
    uint64_t visited[MAXN + 1];
    uint64_t mask_sum;
    uint64_t mismatches;
    uint64_t chunk_end_err;
    uint64_t plane_err;
    uint64_t ex[MAXEX];
    int nex;
} acc_t;

static int g_m, g_k, g_method; /* method bit0 = pop, bit1 = bs */
static uint64_t g_adj[MAXN];
static uint64_t g_nchunks;
static int g_chunk_bits;
static uint64_t g_next_chunk;

static inline int popc(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz(uint64_t x) { return __builtin_ctzll(x); }

/* independent per-subset test: returns degree if G[S] regular, else -1 */
static inline int test_pop(uint64_t S) {
    uint64_t T = S;
    int u = ctz(T);
    T &= T - 1;
    int d0 = popc(g_adj[u] & S);
    while (T) {
        u = ctz(T);
        T &= T - 1;
        if (popc(g_adj[u] & S) != d0) return -1;
    }
    return d0;
}

/* bit-sliced test: P[b] bit u = bit b of deg_S(u) */
static inline int test_bs(const uint64_t *P, uint64_t S) {
    int d = 0;
    for (int b = 0; b < NB; b++) {
        uint64_t x = P[b] & S;
        if (x == S) d |= 1 << b;
        else if (x != 0) return -1;
    }
    return d;
}

static inline void planes_add(uint64_t *P, uint64_t M) {
    uint64_t c = M;
    for (int b = 0; b < NB; b++) {
        uint64_t t = P[b] & c;
        P[b] ^= c;
        c = t;
    }
}
static inline void planes_sub(uint64_t *P, uint64_t M) {
    uint64_t br = M;
    for (int b = 0; b < NB; b++) {
        uint64_t t = ~P[b] & br;
        P[b] ^= br;
        br = t;
    }
}
static void planes_init(uint64_t *P, uint64_t S) {
    for (int b = 0; b < NB; b++) P[b] = 0;
    for (int u = 0; u < g_m; u++) {
        int d = popc(g_adj[u] & S);
        for (int b = 0; b < NB; b++)
            if ((d >> b) & 1) P[b] |= 1ULL << u;
    }
}
static int planes_check(const uint64_t *P, uint64_t S) {
    int err = 0;
    for (int u = 0; u < g_m; u++) {
        int d = popc(g_adj[u] & S), e = 0;
        for (int b = 0; b < NB; b++)
            if ((P[b] >> u) & 1) e |= 1 << b;
        if (d != e) err++;
    }
    return err;
}

static void *worker(void *arg) {
    acc_t *A = (acc_t *)arg;
    const int k = g_k, method = g_method;
    for (;;) {
        uint64_t j = __atomic_fetch_add(&g_next_chunk, 1, __ATOMIC_RELAXED);
        if (j >= g_nchunks) break;
        uint64_t i0 = j << g_chunk_bits, i1 = (j + 1) << g_chunk_bits;
        uint64_t S = i0 ^ (i0 >> 1);
        uint64_t P[NB];
        if (method & 2) planes_init(P, S);
        uint64_t i = i0;
        for (;;) {
            int s = popc(S);
            A->visited[s]++;
            A->mask_sum += S;
            if (s >= k) {
                int rp = -1, rb = -1;
                if (method & 1) rp = test_pop(S);
                if (method & 2) rb = test_bs(P, S);
                if (method == 3 && rp != rb) A->mismatches++;
                if (rp >= 0) A->hist_pop[s][rp]++;
                if (rb >= 0) A->hist_bs[s][rb]++;
                int r = (method & 1) ? rp : rb;
                if (r >= 0 && A->nex < MAXEX) A->ex[A->nex++] = S;
            }
            i++;
            if (i == i1) break;
            int v = ctz(i);
            uint64_t bit = 1ULL << v;
            S ^= bit;
            if (method & 2) {
                if (S & bit) planes_add(P, g_adj[v]);
                else planes_sub(P, g_adj[v]);
            }
        }
        uint64_t last = i1 - 1;
        if (S != (last ^ (last >> 1))) A->chunk_end_err++;
        if (method & 2) A->plane_err += planes_check(P, S);
    }
    return NULL;
}

static double now_s(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

static uint64_t binom(int n, int r) {
    if (r < 0 || r > n) return 0;
    unsigned __int128 c = 1;
    for (int i = 1; i <= r; i++) c = c * (n - r + i) / i;
    return (uint64_t)c;
}

/* naive re-verification of an example subset using an explicit matrix */
static void print_example(uint64_t S) {
    int vs[MAXN], n = 0;
    for (int u = 0; u < g_m; u++)
        if ((S >> u) & 1) vs[n++] = u;
    printf("    S={");
    for (int a = 0; a < n; a++) printf("%s%d", a ? "," : "", vs[a]);
    printf("} induced degrees=[");
    for (int a = 0; a < n; a++) {
        int d = 0;
        for (int b = 0; b < n; b++)
            if (a != b && ((g_adj[vs[a]] >> vs[b]) & 1)) d++;
        printf("%s%d", a ? "," : "", d);
    }
    printf("]\n");
}

typedef struct {
    uint64_t total_pop, total_bs, mismatches, integrity_bad;
    int maxsize_pop, maxsize_bs;
    double secs;
} result_t;

static void run_graph(int nthreads, int quiet, int nexamples, const char *label, result_t *R) {
    uint64_t N = 1ULL << g_m;
    g_chunk_bits = g_m > 12 ? g_m - 12 : 0; /* <= 4096 chunks */
    g_nchunks = N >> g_chunk_bits;
    g_next_chunk = 0;
    if (nthreads < 1) nthreads = 1;
    acc_t *acc = calloc(nthreads, sizeof(acc_t));
    pthread_t *th = calloc(nthreads, sizeof(pthread_t));
    double t0 = now_s();
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, &acc[t]);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    double t1 = now_s();
    acc_t *T = calloc(1, sizeof(acc_t));
    for (int t = 0; t < nthreads; t++) {
        for (int s = 0; s <= MAXN; s++) {
            T->visited[s] += acc[t].visited[s];
            for (int d = 0; d <= MAXN; d++) {
                T->hist_pop[s][d] += acc[t].hist_pop[s][d];
                T->hist_bs[s][d] += acc[t].hist_bs[s][d];
            }
        }
        T->mask_sum += acc[t].mask_sum;
        T->mismatches += acc[t].mismatches;
        T->chunk_end_err += acc[t].chunk_end_err;
        T->plane_err += acc[t].plane_err;
        for (int e = 0; e < acc[t].nex && T->nex < MAXEX; e++) T->ex[T->nex++] = acc[t].ex[e];
    }
    /* integrity */
    uint64_t tot = 0;
    int size_ok = 1;
    for (int s = 0; s <= g_m; s++) {
        tot += T->visited[s];
        if (T->visited[s] != binom(g_m, s)) size_ok = 0;
    }
    unsigned __int128 NN = (unsigned __int128)N;
    uint64_t expect_sum = (uint64_t)((NN * (NN - 1)) / 2); /* mod 2^64 */
    int sum_ok = (T->mask_sum == expect_sum);
    int integ_bad = (!size_ok) + (!sum_ok) + (tot != N) + (T->chunk_end_err != 0) + (T->plane_err != 0);

    uint64_t tp = 0, tb = 0;
    int mp = -1, mb = -1;
    for (int s = g_k; s <= g_m; s++)
        for (int d = 0; d < s; d++) {
            tp += T->hist_pop[s][d];
            tb += T->hist_bs[s][d];
            if (T->hist_pop[s][d]) mp = s;
            if (T->hist_bs[s][d]) mb = s;
        }
    R->total_pop = tp; R->total_bs = tb; R->mismatches = T->mismatches;
    R->integrity_bad = integ_bad; R->maxsize_pop = mp; R->maxsize_bs = mb; R->secs = t1 - t0;

    const char *mname = g_method == 1 ? "pop" : g_method == 2 ? "bs" : "both";
    if (quiet) {
        printf("%s m=%d k=%d method=%s regular_ge_k: pop=%llu bs=%llu max_regular_size(>=k): pop=%d bs=%d "
               "mismatches=%llu integrity=%s time=%.3fs\n",
               label, g_m, g_k, mname, (unsigned long long)tp, (unsigned long long)tb, mp, mb,
               (unsigned long long)T->mismatches, integ_bad ? "FAIL" : "ok", t1 - t0);
    } else {
        int ne = 0;
        for (int u = 0; u < g_m; u++) ne += popc(g_adj[u]);
        ne /= 2;
        printf("graph %s: m=%d edges=%d\n  degree sequence:", label, g_m, ne);
        for (int u = 0; u < g_m; u++) printf(" %d", popc(g_adj[u]));
        printf("\n  threshold k=%d method=%s threads=%d chunks=%llu chunk_size=2^%d\n", g_k, mname, nthreads,
               (unsigned long long)g_nchunks, g_chunk_bits);
        printf("  integrity: visited=%llu (2^%d=%llu) per-size==binomial:%s mask-sum:%s chunk-end-errors=%llu "
               "plane-errors=%llu -> %s\n",
               (unsigned long long)tot, g_m, (unsigned long long)N, size_ok ? "yes" : "NO", sum_ok ? "ok" : "BAD",
               (unsigned long long)T->chunk_end_err, (unsigned long long)T->plane_err, integ_bad ? "FAIL" : "ok");
        uint64_t tested = 0;
        for (int s = g_k; s <= g_m; s++) tested += T->visited[s];
        printf("  subsets with |S|>=k tested: %llu\n", (unsigned long long)tested);
        if (g_method & 1) printf("  [pop] regular induced subgraphs with |S|>=%d: %llu  (largest size found: %d)\n", g_k,
                                 (unsigned long long)tp, mp);
        if (g_method & 2) printf("  [bs ] regular induced subgraphs with |S|>=%d: %llu  (largest size found: %d)\n", g_k,
                                 (unsigned long long)tb, mb);
        if (g_method == 3) printf("  per-subset pop/bs disagreements: %llu\n", (unsigned long long)T->mismatches);
        printf("  histogram (size, degree): count%s\n", g_method == 3 ? "  [pop | bs]" : "");
        for (int s = g_k; s <= g_m; s++)
            for (int d = 0; d < s; d++) {
                uint64_t a = T->hist_pop[s][d], b = T->hist_bs[s][d];
                if (a || b) {
                    if (g_method == 3) printf("    s=%2d d=%2d : %llu | %llu\n", s, d, (unsigned long long)a, (unsigned long long)b);
                    else printf("    s=%2d d=%2d : %llu\n", s, d, (unsigned long long)(g_method == 1 ? a : b));
                }
            }
        if (g_k <= 2) {
            int alpha = 0, omega = 0;
            uint64_t(*H)[MAXN + 1] = (g_method & 1) ? T->hist_pop : T->hist_bs;
            for (int s = 1; s <= g_m; s++) {
                if (H[s][0]) alpha = s;
                if (H[s][s - 1]) omega = s;
            }
            printf("  from histogram: independence number=%d clique number=%d\n", alpha, omega);
        }
        if (T->nex && nexamples > 0) {
            printf("  examples (re-verified naively):\n");
            for (int e = 0; e < T->nex && e < nexamples; e++) print_example(T->ex[e]);
        }
        printf("  wall time: %.3f s\n", t1 - t0);
    }
    fflush(stdout);
    free(acc); free(th); free(T);
}

static int parse_g6(const char *line, int *m_out) {
    const unsigned char *p = (const unsigned char *)line;
    if (strncmp(line, ">>graph6<<", 10) == 0) p += 10;
    if (*p < 63 || *p > 126) return -1;
    int n = *p++ - 63;
    if (n == 63) return -2; /* large format unsupported (n>62) */
    if (n > MAXN) return -2;
    for (int u = 0; u < MAXN; u++) g_adj[u] = 0;
    int bitpos = 6, cur = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (bitpos == 6) {
                if (*p < 63 || *p > 126) return -3;
                cur = *p++ - 63;
                bitpos = 0;
            }
            int bit = (cur >> (5 - bitpos)) & 1;
            bitpos++;
            if (bit) {
                g_adj[i] |= 1ULL << j;
                g_adj[j] |= 1ULL << i;
            }
        }
    *m_out = n;
    return 0;
}

int main(int argc, char **argv) {
    const char *efile = NULL, *gfile = NULL;
    int k = -1, nthreads = 4, quiet = 0, nex = 10;
    g_method = 1;
    for (int a = 1; a < argc; a++) {
        if (!strcmp(argv[a], "-e") && a + 1 < argc) efile = argv[++a];
        else if (!strcmp(argv[a], "-g") && a + 1 < argc) gfile = argv[++a];
        else if (!strcmp(argv[a], "-k") && a + 1 < argc) k = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-t") && a + 1 < argc) nthreads = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-x") && a + 1 < argc) nex = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-q")) quiet = 1;
        else if (!strcmp(argv[a], "-M") && a + 1 < argc) {
            a++;
            if (!strcmp(argv[a], "pop")) g_method = 1;
            else if (!strcmp(argv[a], "bs")) g_method = 2;
            else if (!strcmp(argv[a], "both")) g_method = 3;
            else { fprintf(stderr, "bad method\n"); return 2; }
        } else { fprintf(stderr, "bad arg %s\n", argv[a]); return 2; }
    }
    if (k < 1 || (!efile == !gfile)) {
        fprintf(stderr, "usage: regcheck (-e f.edges | -g f.g6) -k K [-t T] [-M pop|bs|both] [-x X] [-q]\n");
        return 2;
    }
    g_k = k;
    result_t R;
    if (efile) {
        FILE *f = fopen(efile, "r");
        if (!f) { perror(efile); return 1; }
        int m, E;
        if (fscanf(f, "%d %d", &m, &E) != 2 || m < 1 || m > MAXN) { fprintf(stderr, "bad header\n"); return 1; }
        g_m = m;
        for (int u = 0; u < MAXN; u++) g_adj[u] = 0;
        int got = 0, bad = 0;
        for (int e = 0; e < E; e++) {
            int u, v;
            if (fscanf(f, "%d %d", &u, &v) != 2) { bad++; break; }
            if (u < 0 || v < 0 || u >= m || v >= m || u == v) { bad++; continue; }
            if ((g_adj[u] >> v) & 1) { fprintf(stderr, "warning: duplicate edge %d %d\n", u, v); }
            g_adj[u] |= 1ULL << v;
            g_adj[v] |= 1ULL << u;
            got++;
        }
        fclose(f);
        if (bad || got != E) { fprintf(stderr, "edge parse problems: bad=%d got=%d E=%d\n", bad, got, E); return 1; }
        for (int u = 0; u < m; u++)
            for (int v = 0; v < m; v++)
                if (((g_adj[u] >> v) & 1) != ((g_adj[v] >> u) & 1)) { fprintf(stderr, "asymmetric!\n"); return 1; }
        run_graph(nthreads, quiet, nex, efile, &R);
        return 0;
    }
    FILE *f = strcmp(gfile, "-") ? fopen(gfile, "r") : stdin;
    if (!f) { perror(gfile); return 1; }
    static char line[1 << 16];
    long idx = 0, ngood = 0, nviol = 0, nbadint = 0, nmism = 0;
    while (fgets(line, sizeof line, f)) {
        size_t L = strlen(line);
        while (L && (line[L - 1] == '\n' || line[L - 1] == '\r' || line[L - 1] == ' ')) line[--L] = 0;
        if (!L) continue;
        int m;
        if (parse_g6(line, &m)) { fprintf(stderr, "graph6 parse error on line %ld\n", idx + 1); return 1; }
        g_m = m;
        char label[64];
        snprintf(label, sizeof label, "#%ld", ++idx);
        run_graph(nthreads, quiet, nex, label, &R);
        uint64_t tot = (g_method & 1) ? R.total_pop : R.total_bs;
        if (tot == 0) ngood++; else nviol++;
        if (R.integrity_bad) nbadint++;
        if (R.mismatches) nmism++;
    }
    printf("SUMMARY graphs=%ld with_no_regular_ge_k=%ld with_regular_ge_k=%ld integrity_failures=%ld "
           "graphs_with_method_mismatch=%ld\n", idx, ngood, nviol, nbadint, nmism);
    return 0;
}
