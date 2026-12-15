# What didn't work

Negative results, so nobody repeats them by accident. None of these is a proof that a better bound doesn't exist.

## G(7): extending 31-vertex witnesses to 32

| When | What was tried | Result |
|---|---|---|
| 16 Oct 2026 | Paul Dyson: 5,575 31-vertex graphs grown from `witnesses/k7-n31.g6` (two rounds of 31 → 30 → 31), tested for extension to 32 vertices (method not stated) | None extends |
| 17 Oct 2026 | About 186,000 31-vertex classes, plus 2,909 more found outside that set and 47 others, each tested for a one-vertex extension (every neighbourhood of the new vertex, solved with CaDiCaL) | All unsatisfiable |
| 14 Dec 2026 | Exact one-vertex extension of `witnesses/k7-n31.g6`: 26,069 forbidden patterns from every subset of size ≥ 6, solved with CaDiCaL (`checkers/extend/`) | Unsatisfiable |
| 14 Dec 2026 | Parallel tempering at m = 32 with every edge free, starting from the best 32-vertex near-miss and from `k7-n31` plus a random vertex (45 min each) | No witness; best costs 17 and 38 |
| 14 to 15 Dec 2026 | Five 8-hour tempering runs at m = 32 (three random starts, two from the near-miss) | No witness |

The one-vertex extension test is in `checkers/extend/` (`ext.c` and `ext.py`). Its self-test: a 16-vertex graph from McKay's G(5) data has no extension, consistent with G(5) = 17, and the same graph minus a vertex re-extends.

## G(8): 37 vertices

Five 8-hour tempering runs at m = 37 from random starts found no witness. Those runs counted only bad subgraphs of size 8 and 9, to make each step cheaper. Every run reached 0 on that restricted count within 11 minutes, but a full recount still found 92 to 194 regular induced subgraphs on 8 or more vertices. **Restricting the cost to sizes k and k + 1 doesn't work at this size**: the search simply moves the problem to larger subgraphs.

## Small bases for an explicit quadratic family

The aim was a graph H on few vertices with cap(H[H]) clearly below cap(P4[P4]) = 22, as a start for a c·k² construction. A linear-programming screen ranked all 954 graphs on 16 vertices with cap 4 from McKay's G(5) data. The exact cap of H[H] was then computed for the 35 best-ranked: every one gave 22, the same as P4[P4]. None beat the P4 tower.

## Near-misses

These are the best graphs found that are **not** witnesses. They may still be useful starting points.

| File | Vertices | Target | Bad regular subgraphs (search's count) | Largest regular induced subgraph (`capbb`) |
|---|---|---|---|---|
| `near-misses/k7-n32-cost17.g6` | 32 | none on ≥ 7 | 17 | 8 vertices |
| `near-misses/k8-n37-cost92.g6` | 37 | none on ≥ 8 | 92 | 10 vertices |
