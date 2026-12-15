# MathSpark: witness graphs for Erdős problem #82

Erdős problem #82 (Erdős, Fajtlowicz and Staton) concerns G(k): the least m such that every graph on m vertices has an induced regular subgraph on at least k vertices. Dyson and McKay write this as N≥k ([arXiv:2604.08215](https://arxiv.org/abs/2604.08215)). A graph on m vertices with no induced regular subgraph on k or more vertices shows that G(k) ≥ m + 1.

This repository holds witnesses for k = 7 to 18 and 94 selected values of k from 19 to 127, found by Connor Bridgeland-Knowles in October 2026 with AI-assisted search code. The repository also includes computational checkers, Lean 4 proofs for four individual graphs and general substitution results, including G(18) ≥ 159.

## Largest witness files for k = 7 to 18

Each row links to one [graph6](https://users.cecs.anu.edu.au/~bdm/data/formats.txt) file. The checks listed apply to that exact graph. Earlier graphs and their [verification records](data/verification/) remain available.

| k | File | Vertices | Bound | Completed checks | First committed |
|---|---|---|---|---|---|
| 7 | [k7-n31.g6](data/witnesses/k7-n31.g6) | 31 | G(7) ≥ 32 | CPU, GPU, branch and bound, CP-SAT, Lean | 16 Oct 2026 |
| 8 | [k8-n36.g6](data/witnesses/k8-n36.g6) | 36 | G(8) ≥ 37 | CPU, GPU, branch and bound, CP-SAT, Lean | 10 Oct 2026 |
| 9 | [k9-n50.g6](data/witnesses/k9-n50.g6) | 50 | G(9) ≥ 51 | GPU, branch and bound, CP-SAT | 13 Oct 2026 (private repository) |
| 10 | [k10-n54.g6](data/witnesses/k10-n54.g6) | 54 | G(10) ≥ 55 | Branch and bound, CP-SAT | 13 Oct 2026 |
| 11 | [k11-n72.g6](data/witnesses/k11-n72.g6) | 72 | G(11) ≥ 73 | Exact module profiles | 12 Oct 2026 (private repository) |
| 12 | [k12-n78.g6](data/witnesses/k12-n78.g6) | 78 | G(12) ≥ 79 | Exact module profiles | 16 Oct 2026 (private repository) |
| 13 | [k13-n90.g6](data/witnesses/k13-n90.g6) | 90 | G(13) ≥ 91 | Exact module profiles | 17 Oct 2026 (private repository) |
| 14 | [k14-n96.g6](data/witnesses/k14-n96.g6) | 96 | G(14) ≥ 97 | Exact module profiles | 13 Oct 2026 (private repository) |
| 15 | [k15-n118.g6](data/witnesses/k15-n118.g6) | 118 | G(15) ≥ 119 | Exact module profiles | 17 Oct 2026 (private repository) |
| 16 | [k16-n123.g6](data/witnesses/k16-n123.g6) | 123 | G(16) ≥ 124 | Exact module profiles | 17 Oct 2026 (private repository) |
| 17 | [k17-n156.g6](data/witnesses/k17-n156.g6) | 156 | G(17) ≥ 157 | [Exact module profiles](data/verification/k17-n156.json) | 17 Oct 2026 (private repository) |
| 18 | [k18-n157.g6](data/witnesses/k18-n157.g6) | 157 | G(18) ≥ 158 | [Exact module profiles](data/verification/k18-n157.json) | 17 Oct 2026 (private repository) |

[Lean proves G(18) ≥ 159](lean/MathSparkLean/G18.lean) by adding two vertices to a 156-vertex graph. Its isomorphism to the stored k = 17 witness was checked outside Lean. The table lists the largest stored graph6 file for each k.

The [data guide](data/README.md) covers [six additional witnesses](data/witnesses/extra/) for k = 9 and 10 and [94 larger graphs](data/witnesses/large/index.csv) with [construction trees](data/constructions/). To rebuild all 94 and check their hashes, run `python3 data/constructions/build_tree.py --check`. This verifies the files against the constructions. The regularity checks are recorded separately in the index.

### Independently validated

External confirmation recorded for each of these exact graphs in October 2026.

| Graph | Edges | Confirmed lower bound |
|---|---|---|
| [30 vertices](data/witnesses/k7-n30.g6) | 227 | G(7) ≥ 31 |
| [36 vertices](data/witnesses/k8-n36.g6) | 316 | G(8) ≥ 37 |

The [31-vertex graph](data/witnesses/k7-n31.g6) (225 edges) is a separate witness. Its [Lean proof](lean/) establishes G(7) ≥ 32. The external confirmation above applies only to the two linked files.

Dyson and McKay give G(7) ≥ 30 in [Theorem 1.2 of their preprint](https://arxiv.org/html/2604.08215v3). External confirmation concerns individual graphs. References to referees in the verification records describe internal AI-assisted checks. This project has not been peer reviewed and makes no claim of priority or optimality.

### What the checks cover

- **CPU** and **GPU** denote complete subset traversals. The [CPU checker](checkers/cpu/regcheck.c) tests regularity two ways. The [CUDA checker](checkers/gpu/) uses a different traversal. Both can run at k − 1 to count the largest regular sets while ruling out all larger ones.
- **Branch and bound** searches over possible subset sizes and degrees. [capbb](checkers/bnb/capbb.c) supports up to 64 vertices and shares its pruning test with the [Lean certificate generator](lean/scripts/gencert.c). The [54-vertex record](data/verification/k10-n54.json) comes from a separate implementation.
- **CP-SAT** asks whether at least k vertices can be selected with a common induced degree. Only an infeasibility result rules this out. [The public checker](checkers/cpsat.py) also requires a positive control at k − 1. It passed for [31](data/verification/k7-n31-cpsat.json), [36](data/verification/k8-n36-cpsat.json) and [50](data/verification/k9-n50-cpsat.json) vertices. For 54 vertices the table uses the [original completed run](data/verification/k10-n54.json). A later single-worker replay reached its 150-second limit with no verdict.
- **Lean** checks the 31- and 36-vertex graphs above. Its other two individual proofs use [42 vertices](data/witnesses/k9-n42.g6) for G(9) ≥ 43 and [44 vertices](data/witnesses/k10-n44.g6) for G(10) ≥ 45. The stronger 50- and 54-vertex bounds are computational.
- **Exact module profiles** cover k = 11 to 18. [The checker](checkers/profiles.py) verifies the edges between blocks, computes feasible sizes and degrees within each block, then combines them at a common degree. It checks all four choices of the two exceptional vertices for k = 12. This avoids enumerating up to 2¹⁵⁷ subsets.

### Reproduce the checks

Run these commands from the repository root. The CPU example tests the threshold 7 directly. Use `-k 6` to count the regular six-vertex subsets too.

```sh
cc -O3 -pthread checkers/cpu/regcheck.c -o regcheck
./regcheck -g data/witnesses/k7-n31.g6 -k 7 -M both
```

For CP-SAT, install NetworkX and OR-Tools (tested with 9.15.6755), then run

```sh
python3 checkers/cpsat.py data/witnesses/k7-n31.g6 7
python3 checkers/cpsat.py data/witnesses/k8-n36.g6 8
python3 checkers/cpsat.py data/witnesses/k9-n50.g6 9
python3 checkers/cpsat.py data/witnesses/k10-n54.g6 10 --seconds 1800
```

For branch and bound and the eight composite witnesses, install NetworkX and run

```sh
cc -O2 checkers/bnb/capbb.c -o capbb
./capbb < data/witnesses/k8-n36.g6
python3 checkers/test_profiles.py
python3 checkers/profiles.py
```

For k = 11 to 18 the expected maximum regular order is k − 1. The checker exits with an error on any mismatch. See [the Lean build instructions](lean/README.md#reproduce) for the four kernel-checked witness bounds.

## Search

`search/regular_induced.py` runs parallel tempering with NumPy and Numba. It uses compiled rows through 62 vertices and a slower Python integer fallback for 63 to 128 vertices. Wide candidates need separate verification. The 54-vertex witness came from a separate explicit-construction search. Each ordinary move flips one vertex pair uv. Only subsets containing both u and v can change regularity, so the search updates the count incrementally. To find larger graphs, a vertex was added to an earlier witness and the search restarted with all edges free to change.

Run from inside `search/`:

```python
import regular_induced as r
print(r.search(dict(r.PARAMS, k=5, m=12), 20, print))
```

## More

- `METHOD.md`: how the search works and why it is fast.
- `NEGATIVE-RESULTS.md`: what was tried and failed (extending 31-vertex graphs to 32, 37-vertex runs, small bases for a quadratic family), with the closest near-misses in `data/near-misses/`.
- `lean/README.md`: the Lean proofs, including general substitution results and G(18) ≥ 159.

## Credit

- The problem is due to Erdős, Fajtlowicz and Staton. G(1) to G(4) are due to Fajtlowicz and collaborators.
- Dyson and McKay ([arXiv:2604.08215](https://arxiv.org/abs/2604.08215)) give G(5) = 17, G(6) ≥ 21 and G(7) ≥ 30, and the N≥k notation used here.
- Some constructions use graphs from Dyson and McKay's published data ([users.cecs.anu.edu.au/~bdm/data](https://users.cecs.anu.edu.au/~bdm/data/)) as building blocks. The k = 14 and k = 16 witnesses each contain two copies of a 20-vertex graph from their set of graphs with no induced regular subgraph on 6 or more vertices. `data/constructions/README.md` lists every block and where it came from.
- Connor Bridgeland-Knowles directed the search and development of the checkers and Lean proofs with Claude (Anthropic), Codex (OpenAI) and Gemini (Google).
- [Codex](https://github.com/codex) contributed the public [CP-SAT checker](checkers/cpsat.py), the [module profile checker](checkers/profiles.py) and [regression tests](checkers/test_profiles.py).

`PROVENANCE.md` explains how this repository was cut from a private one and how the dates were kept.

## Licence

Code (`checkers/`, `search/`, `lean/`) is under the MIT licence in `LICENSE`. Everything in `data/` (witness graphs, receipts, near-misses and construction blocks) is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/): please credit Connor Bridgeland-Knowles if you use them. Building blocks taken from Dyson and McKay's published data remain theirs; credit them for those (see `data/constructions/README.md`).
