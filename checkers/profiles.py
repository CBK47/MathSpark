"""Recompute the largest regular induced order of the eight composite witnesses.

Run from the repo root with NetworkX installed and capbb built as in README.md.
Block sizes describe the vertex labelling only. We check the partition against
every cross-block edge and derive all feasible degrees from the graph itself.
"""

from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import subprocess

import networkx as nx


# Consecutive blocks, followed by two exceptional vertices for k = 12 only.
BLOCKS = {
    11: [4, 16, 16, 16, 16, 4],
    12: [6, 16, 16, 16, 16, 6],
    13: [4, 4, 16, 4, 31, 31],
    14: [16, 4, 20, 16, 20, 16, 4],
    15: [16, 16, 16, 4, 4, 31, 31],
    16: [4, 16, 16, 16, 20, 20, 31],
    17: [16, 16, 31, 31, 31, 31],
    18: [16, 1, 16, 31, 31, 31, 31],
}


def partition(graph, sizes):
    blocks = []
    start = 0
    for size in sizes:
        blocks.append(range(start, start + size))
        start += size
    neighbours = [[] for _ in blocks]
    for i, j in combinations(range(len(blocks)), 2):
        edges = {graph.has_edge(u, v) for u in blocks[i] for v in blocks[j]}
        if len(edges) != 1:
            raise ValueError(f"non-uniform edges between blocks {i} and {j}")
        if edges.pop():
            neighbours[i].append(j)
            neighbours[j].append(i)
    return blocks, neighbours


def profile(graph, block, anchors):
    # Index by selected size and common degree (including selected anchors).
    # Each entry records the possible contributions back to each anchor.
    table = defaultdict(dict)
    if not anchors:
        data = nx.to_graph6_bytes(graph.subgraph(block), header=False)
        output = subprocess.check_output(["./capbb", "-p"], input=data)
        for line in output.splitlines():
            size, degree = map(int, line.split())
            table[size][degree] = {()}
        if 0 not in table.get(1, {}):
            raise ValueError("capbb omitted the singleton profile")
    else:
        # Only the 78-vertex witness needs this case. Its blocks have size ≤ 16.
        for size in range(1, len(block) + 1):
            for subset in combinations(block, size):
                members = set(subset)
                selected = members.union(anchors)
                degree = len(selected.intersection(graph[subset[0]]))
                if all(len(selected.intersection(graph[v])) == degree for v in subset[1:]):
                    counts = tuple(len(members.intersection(graph[v])) for v in anchors)
                    table[size].setdefault(degree, set()).add(counts)
    return table


def maximum(graph, blocks, neighbours, anchors):
    tables = [profile(graph, block, anchors) for block in blocks]
    # Any subset of the at most two anchors alone is regular.
    best = len(anchors)
    internal = [sum(graph.has_edge(v, u) for u in anchors) for v in anchors]
    for sizes in product(*[[0, *table] for table in tables]):
        order = sum(sizes) + len(anchors)
        if order <= best:
            continue
        occupied = [i for i, size in enumerate(sizes) if size]
        outside = {i: sum(sizes[j] for j in neighbours[i]) for i in occupied}
        # The first occupied block fixes the possible common degrees D.
        first = occupied[0]
        for degree in tables[first][sizes[first]]:
            target = degree + outside[first]
            choices = []
            for i in occupied:
                counts = tables[i][sizes[i]].get(target - outside[i])
                if not counts:
                    break
                choices.append(counts)
            else:
                for contributions in product(*choices):
                    if all(base + sum(row[j] for row in contributions) == target
                           for j, base in enumerate(internal)):
                        best = order
                        break
    return best


def main():
    for k, sizes in BLOCKS.items():
        n = sum(sizes) + (2 if k == 12 else 0)
        path = Path(f"data/witnesses/k{k}-n{n}.g6")
        graph = nx.from_graph6_bytes(path.read_bytes().strip())
        if len(graph) != n:
            raise ValueError(f"{path}: expected {n} vertices")
        blocks, neighbours = partition(graph, sizes)
        anchors = range(sum(sizes), n)
        cap = max(maximum(graph, blocks, neighbours, chosen)
                  for length in range(len(anchors) + 1)
                  for chosen in combinations(anchors, length))
        print(f"{path}: maximum regular order {cap}", flush=True)
        if cap != k - 1:
            raise SystemExit(f"expected {k - 1}, got {cap}")


if __name__ == "__main__":
    main()
