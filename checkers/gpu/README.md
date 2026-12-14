# GPU checker

`regcheck-gpu.cu` is an exhaustive CUDA checker for regular induced subgraphs on at least k vertices. It walks every vertex subset by plain binary mask, independently of the CPU checker's Gray-code order and bit-sliced counters. It does no sampling and no symmetry reduction, and it does not stop early: every mask feeds the integrity counters even after a forbidden subset is found.

Build (it was developed on an NVIDIA GB10, `sm_121`; change `-arch` for other GPUs):

```sh
nvcc -O3 -arch=sm_121 regcheck-gpu.cu -o regcheck-gpu-core
```

`regcheck_gpu.py` is the host wrapper. It splits the work into chunks, keeps a resumable checkpoint and writes the JSON result:

```sh
python3 regcheck_gpu.py -g graph.g6 -k 10 --checkpoint graph-check.json
```

The JSON output includes `regular_ge_k`, `max_regular_size` (sizes >= k only, or -1), a histogram keyed by `size,degree`, subsets visited per size, a mask checksum and an integrity verdict. Graphs on 1 to 62 vertices are supported. Exit codes: 0 no forbidden subset, 1 forbidden subset found, 2 invalid input, 3 integrity or CUDA failure. A run that does not finish gives no verdict.

## Cross-check against the CPU checker

`cross-check/` holds the results of the trust suite run on 11 October 2026. It covers 79 cases: 12 tiny graphs, 15 random graphs on 20 to 34 vertices, 3 graphs with planted regular subgraphs, 40 alternative 30-vertex k = 7 witnesses, and the k = 7 to 10 witnesses up to 42 vertices. On every case the full size-and-degree histogram from the GPU checker matched the CPU checker's exactly (`validation-summary.json`, `trust.json`). The harness scripts that ran the suite depended on the private research repository's layout, so they are not included here.
