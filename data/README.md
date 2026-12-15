# Data

Everything here is under CC BY 4.0 (see the top-level README). Graphs are in [graph6](https://users.cecs.anu.edu.au/~bdm/data/formats.html) format; `.g6.xz` files are xz-compressed graph6. A graph on m vertices with no induced regular subgraph on k or more vertices shows G(k) ≥ m + 1.

| Folder | What's in it | How it was checked |
|---|---|---|
| `witnesses/` | The best witness for each k from 7 to 18, plus smaller ones kept because they are fully checked. The top-level README lists the largest for each k | k ≤ 10: every subset (CPU or GPU), branch and bound, or Lean. k ≥ 11: exact profiles of the pieces, two programs |
| `witnesses/extra/` | Six more witnesses for k = 9 and 10, each from a different search run and not isomorphic to any other graph here (or its complement) | `capbb` exact branch and bound, `verification/extra-capbb.txt` |
| `witnesses/large/` | 94 constructed witnesses for k = 19 to 127, with `index.csv` (bound, SHA-256, date, construction tree) | Two programs on the built graph, both confirming the cap is k − 1 (see below) |
| `verification/` | Receipts for `witnesses/` and `witnesses/extra/`: checker output, histograms, profile computations | |
| `constructions/` | The building blocks the large graphs are made from (`constructions/blocks.csv`) and one construction tree per large witness (`constructions/trees/`) | See the `profile_exact` flag in blocks.csv for the scope of each check |
| `near-misses/` | The closest non-witnesses found for k = 7 (32 vertices) and k = 8 (37 vertices) | `capbb`, see `../NEGATIVE-RESULTS.md` |

## Two kinds of evidence

- **Checked graph by graph** (k ≤ 10 and `witnesses/extra/`): a program looked at the actual graph and found no regular induced subgraph on k or more vertices. Four of these are also proved in Lean (`../lean/`).
- **Checked from a construction** (k ≥ 11 and `witnesses/large/`): the graph is built by substituting smaller graphs into a template, and its largest regular induced subgraph is computed from the exact (size, degree) profiles of the pieces. That is sound but less direct, and it relies on the pieces' profiles being right. The two programs that checked these graphs were written separately but use the same method, so they are not fully independent. None of this has been reviewed by a person.

## Reproducing the checks

From the repository root, follow the [checker instructions](../README.md#reproduce-the-checks). The public module profile checker recomputed the maximum regular orders for all eight stored witnesses from k = 11 to 18 on 15 December 2026. Each maximum was exactly k − 1.

For the 94 larger graphs, `python3 data/constructions/build_tree.py --check` checks graph identity. The regularity results in the index come from the two earlier verification programs.

## Large witnesses (`witnesses/large/`)

Each row of `index.csv` passed two checks on the built graph file (matched by SHA-256): a referee program and a modular-decomposition profiler, both confirming the largest regular induced subgraph has exactly k − 1 vertices. The graphs were found by an evolutionary search over construction trees on 17 to 19 October 2026 and first committed to the private research repository on 21 October 2026.

Some rows are beaten by the P4 tower, which Lean proves for every level (`erdosG_P4_tower` in `../lean/MathSparkLean/P4Tower.lean`): G(k) ≥ 257 for k ≥ 23, ≥ 1,025 for k ≥ 53 and ≥ 4,097 for k ≥ 120. The `note` column marks those rows (k = 53 to 56 and 122 to 127).

The largest-k row here is k = 127 (G(127) ≥ 3,340). Graphs for larger k exist in the research repository but have only one check, or none, so they are not included.
