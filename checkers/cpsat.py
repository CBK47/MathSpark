"""Check a graph6 witness at threshold k, with a positive control at k-1."""

import argparse
import hashlib
import json
from pathlib import Path

import networkx as nx
import ortools
from ortools.sat.python import cp_model


def check(graph, threshold, seconds):
    model = cp_model.CpModel()
    selected = [model.new_bool_var(f"x{i}") for i in graph]
    degree = model.new_int_var(0, len(graph) - 1, "d")
    model.add(sum(selected) >= threshold)
    for v in graph:
        model.add(sum(selected[u] for u in graph[v]) == degree).only_enforce_if(selected[v])
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = seconds
    status = solver.solve(model)
    result = {"threshold": threshold, "status": solver.status_name(status)}
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        vertices = [v for v in graph if solver.value(selected[v])]
        degrees = set(dict(graph.subgraph(vertices).degree()).values())
        if len(vertices) < threshold or degrees != {solver.value(degree)}:
            raise ValueError("invalid solver witness")
        result.update(vertices=vertices, degree=solver.value(degree))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("k", type=int)
    parser.add_argument("--seconds", type=float, default=300)
    args = parser.parse_args()
    data = args.file.read_bytes()
    graph = nx.from_graph6_bytes(data.strip())
    if not 2 <= args.k <= len(graph) or args.seconds <= 0:
        parser.error("require 2 <= k <= n and a positive time limit")
    control = check(graph, args.k - 1, args.seconds)
    test = check(graph, args.k, args.seconds)
    passed = "vertices" in control and test["status"] == "INFEASIBLE"
    print(json.dumps(dict(graph_sha256=hashlib.sha256(data).hexdigest(), n=len(graph),
                          ortools=ortools.__version__, control=control, test=test,
                          passed=passed), indent=2))
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
