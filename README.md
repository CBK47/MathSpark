# MathSpark: witness graphs for Erdős problem #82

Erdős problem #82 (Erdős, Fajtlowicz and Staton) concerns G(k): the least m such that every graph on m vertices has an induced regular subgraph on at least k vertices. Dyson and McKay write this as N≥k ([arXiv:2604.08215](https://arxiv.org/abs/2604.08215)). A graph on m vertices with no induced regular subgraph on k or more vertices shows that G(k) ≥ m + 1.

This repository holds such graphs for k = 7 to 16, found by Connor Bridgeland-Knowles in October 2026 with AI-assisted search code. It also includes the checkers used to verify them and Lean 4 proofs of four of the bounds and of general substitution results, including G(18) ≥ 159.

## Witnesses

| k | File | Vertices | Bound | How it was checked | First committed |
|---|---|---|---|---|---|
| 7 | `witnesses/k7-n30.g6` | 30 | G(7) ≥ 31 | CPU, GPU | 10 Oct 2026 |
| 7 | `witnesses/k7-n31.g6` | 31 | G(7) ≥ 32 | CPU, CP-SAT, Lean | 16 Oct 2026 |
| 8 | `witnesses/k8-n36.g6` | 36 | G(8) ≥ 37 | CPU, GPU, Lean | 10 Oct 2026 |
| 9 | `witnesses/k9-n40.g6` | 40 | G(9) ≥ 41 | CPU, GPU | 11 Oct 2026 |
| 9 | `witnesses/k9-n42.g6` | 42 | G(9) ≥ 43 | CPU, Lean | 12 Oct 2026 |
| 9 | `witnesses/k9-n43.g6` | 43 | G(9) ≥ 44 | CPU, GPU | 12 Oct 2026 |
| 9 | `witnesses/k9-n50.g6` | 50 | G(9) ≥ 51 | GPU, branch and bound | 13 Oct 2026 (private repository) |
| 10 | `witnesses/k10-n42.g6` | 42 | G(10) ≥ 43 | CPU, GPU | 11 Oct 2026 |
| 10 | `witnesses/k10-n44.g6` | 44 | G(10) ≥ 45 | CPU, Lean | 12 Oct 2026 |
| 10 | `witnesses/k10-n54.g6` | 54 | G(10) ≥ 55 | Branch and bound, CP-SAT (tools not in this repository) | 13 Oct 2026 |
| 11 | `witnesses/k11-n72.g6` | 72 | G(11) ≥ 73 | Construction: hand proof, two referees | 12 Oct 2026 (private repository) |
| 12 | `witnesses/k12-n78.g6` | 78 | G(12) ≥ 79 | Exact module profiles, independent replay | 16 Oct 2026 (private repository) |
| 13 | `witnesses/k13-n90.g6` | 90 | G(13) ≥ 91 | Exact module profiles, independent referee | 17 Oct 2026 (private repository) |
| 14 | `witnesses/k14-n96.g6` | 96 | G(14) ≥ 97 | Exact composition computation, independent referee | 13 Oct 2026 (private repository) |
| 15 | `witnesses/k15-n118.g6` | 118 | G(15) ≥ 119 | Exact module profiles, independent referee | 17 Oct 2026 (private repository) |
| 16 | `witnesses/k16-n123.g6` | 123 | G(16) ≥ 124 | Exact module profiles, independent referee | 17 Oct 2026 (private repository) |

Graphs are in [graph6](https://users.cecs.anu.edu.au/~bdm/data/formats.html) format. The best published bound for k = 7 is G(7) ≥ 30 (Dyson and McKay), and they give no finite bounds for k ≥ 8. For each k the last row is the best bound here; earlier rows are smaller witnesses kept because they are fully checked by exhaustive search or Lean. These are computer-checked lower bounds, not peer reviewed. No claim is made that they are records or the first such bounds.

- **CPU:** `checkers/cpu/regcheck.c` visits all 2^m vertex subsets and tests each with two independent regularity methods. The receipts in `verification/` were run at threshold k − 1, so they record the full histogram of regular subgraphs and show the largest has k − 1 vertices.
- **GPU:** `checkers/gpu/` is a separate CUDA enumerator, cross-checked against the CPU checker on 79 graphs (see its README).
- **Lean:** `lean/` proves G(7) ≥ 32, G(8) ≥ 37, G(9) ≥ 43 and G(10) ≥ 45 from these witnesses in the Lean kernel, using only Lean's standard axioms. See `lean/README.md`.
- **Branch and bound:** `checkers/bnb/capbb.c` computes the exact largest induced regular subgraph for graphs up to 64 vertices. It reuses the pruning test of the Lean certificate generator (`lean/scripts/gencert.c`), so it is independent of the GPU checker but not of the Lean pipeline.
- **k9-n50:** a complete GPU traversal (`verification/k9-n50-gpu.json`, about 4 hours) and `capbb` (`verification/k9-n50-bnb.txt`) both find the largest induced regular subgraph has 8 vertices. The exhaustive CPU checker was not run to completion on this graph.
- **k = 11 to 16:** these graphs are built from smaller pieces (lexicographic substitutions and module swaps), so their largest induced regular subgraph is computed from the exact (size, degree) profiles of the pieces rather than by visiting every subset, which is out of reach at these sizes. The receipts in `verification/` record each computation and its independent check; the tools that produced them are in the private research repository. The k = 14 bound has one such check, the others two.
- **k10-n54:** checked by an exhaustive branch-and-bound search and a CP-SAT model in the private research repository. `verification/k10-n54.json` records those runs. A 54-vertex graph is beyond the exhaustive checkers here.

Reproduce a CPU check:

```sh
cc -O3 -pthread checkers/cpu/regcheck.c -o regcheck
./regcheck -g witnesses/k7-n31.g6 -k 7 -M both
```

## Search

`search/regular_induced.py` is the parallel-tempering search behind most of these witnesses (the file is its 16 October version; earlier versions are in the history). The 54-vertex graph came from an explicit-construction search that is not included. It runs parallel tempering over graphs on m vertices: each move flips one vertex pair, and the cost is the number of induced regular subgraphs on at least k vertices. A flip of uv only affects subgraphs containing both u and v, so the change in cost is counted incrementally with a constraint-propagating search. It needs NumPy and Numba. To find larger graphs, a vertex was added to an earlier witness and the search restarted with all edges free to change.

Run from inside `search/`:

```python
import regular_induced as r
print(r.search(dict(r.PARAMS, k=5, m=12), 20, print))
```

## More

- `METHOD.md`: how the search works and why it is fast.
- `NEGATIVE-RESULTS.md`: what was tried and failed (extending 31-vertex graphs to 32, 37-vertex runs, small bases for a quadratic family), with the closest near-misses in `near-misses/`.
- `lean/README.md`: the Lean proofs, including general substitution results and G(18) ≥ 159.

## Credit

- The problem is due to Erdős, Fajtlowicz and Staton. G(1) to G(4) are due to Fajtlowicz and collaborators.
- Dyson and McKay ([arXiv:2604.08215](https://arxiv.org/abs/2604.08215)) give G(5) = 17, G(6) ≥ 21 and G(7) ≥ 30, and the N≥k notation used here.
- Search, checker and proof code were written with Claude (Anthropic), Codex (OpenAI) and Gemini (Google) models, directed by Connor Bridgeland-Knowles.

`PROVENANCE.md` explains how this repository was cut from a private one and how the dates were kept.

## Licence

Code (`checkers/`, `search/`, `lean/`) is under the MIT licence in `LICENSE`. The witness graphs and receipts (`witnesses/`, `verification/`) are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/): please credit Connor Bridgeland-Knowles if you use them.
