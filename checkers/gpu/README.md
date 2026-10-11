# regcheck-gpu (MS-42)

An exhaustive CUDA checker for regular induced subgraphs on **at least k** vertices. It enumerates binary masks independently of the CPU checker's Gray code and bit-sliced counters. No sampling, symmetry reduction, or early success termination is used: every mask contributes to integrity counters even when a forbidden subset has already been found.

Build **on GB10**, using no more than four CPU cores:

```sh
/usr/local/cuda/bin/nvcc --threads 1 -O3 -arch=sm_121 research/erdos82/MS-42/regcheck-gpu.cu -o research/erdos82/MS-42/regcheck-gpu-core
cc -O3 -pthread results/erdos82/regcheck.c -o research/erdos82/MS-42/regcheck-cpu
```

Run from the repository root on GB10:

```sh
research/erdos82/MS-42/regcheck-gpu -g graph.g6 -k 10 --checkpoint results/erdos82/MS-42/graph-check.json
research/erdos82/MS-42/regcheck-gpu -e graph.edges -k 10 --checkpoint results/erdos82/MS-42/graph-check.json
```

Use graph6 or edges for a checkpoint, retaining exactly the same adjacency and threshold when resuming. Rerun the same command after interruption. A checkpoint's executable SHA256, adjacency, threshold and chunk geometry must match. Checkpoint checksums reject corruption; temporary-file replacement preserves completed chunks. For multi-line graph6, checkpoints gain `.0`, `.1`, etc. Never run two writers against the same checkpoint.

Output is JSON, including `regular_ge_k`, `max_regular_size` (restricted to sizes >=k, or -1), `hist` keyed by `size,degree`, `visited` by size, `visited_total`, modulo-2^64 mask sum, integrity verdict, and timing. Graphs support 1..62 vertices. Exit statuses: 0 no forbidden subset, 1 forbidden subset found, 2 invalid input/identity, 3 integrity/CUDA failure. An unfinished/crashed run supplies no final verdict. Device failure is never interpreted as a witness.

`gpu_seconds` measures per-chunk launch, enumeration and device readback, including host scheduling delays. `wall_seconds` additionally includes CUDA/process startup, pipe transfer and checkpoint writes up to the final chunk. Benchmark comparisons use the latter; measurements are affected by shared-machine load.

The trust suite runs under nohup:

```sh
nohup taskset -c 0-3 nice -n 5 .venv/bin/python -u research/erdos82/MS-42/validate.py > results/erdos82/MS-42/validation.log 2>&1 < /dev/null &
```

It compares full histograms with both CPU methods, including k-1 controls. Fresh CPU results are cached; partial CPU output is not saved as completed evidence. Archived full MS-32 CPU checks are reused at m37..41. The m42 comparison waits up to two hours for MS-32's independent CPU check; if none completes it starts a four-thread traversal. Any run that might exceed 30 minutes remains under the outer nohup job. The optional full GPU timing driver is `benchmark.py`.

Only `trust.json` with PASS means the complete trust suite succeeded. `finish.py` records the complete 79-case summary and provenance. `watch.py` then polls MS-32 k10-m43.g6 through k10-m48.g6 and all k11-*.g6/k12-*.g6 every 30 seconds, checking serially at the corresponding threshold. The m43 k10 failed-search graph is checked once as a control expecting forbidden subsets. The monitor requires trust PASS and a matching validated CUDA executable; it snapshots exact input bytes and stores verdicts in `ladder.json`. It stops once trust PASS and the current queue is checked, or at 15:00 BST on 11 October 2026 at the latest. A candidate check still running at cutoff is stopped with completed chunks preserved; it supplies no verdict. The independent trust suite is left intact. It never claims a new bound. New bounds still require Forge `verify()` True and CPU regcheck, unless the human explicitly changes that rule.

Host-contract tests are in `tests/test_regcheck_gpu.py`; the exhaustive GPU trust suite runs only on GB10. See `kanban/notes/MS-42.md` for progress and limitations.
