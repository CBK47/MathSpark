"""Run from the repository root after building capbb as in README.md."""

from itertools import combinations
import subprocess
import unittest

import networkx as nx

from profiles import maximum, partition


class CheckerTests(unittest.TestCase):
    def test_graph6_order_boundary(self):
        for n in (62, 63, 64):
            graph = nx.empty_graph(n)
            graph.add_edge(0, n - 1)
            data = nx.to_graph6_bytes(graph, header=False)
            result = subprocess.check_output(["./capbb"], input=data)
            order, cap, degree, mask, _ = result.split()
            self.assertEqual((int(order), int(cap), int(degree)), (n, n - 1, 0))
            self.assertIn(int(mask, 16), {(1 << (n - 1)) - 1, (1 << n) - 2})

    def test_invalid_graph6(self):
        oversized = nx.to_graph6_bytes(nx.empty_graph(65), header=False)
        for data in (oversized, b"~??", b"B", b"AB", b"A??"):
            result = subprocess.run(["./capbb"], input=data, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")

    def test_anchor_profiles_against_subsets(self):
        graph = nx.path_graph(3)
        graph.add_edges_from((u, v) for u in range(3) for v in (3, 4))
        graph.add_edges_from([(0, 5), (3, 5), (1, 6), (5, 6)])
        blocks, neighbours = partition(graph, [3, 2])
        for anchors in ((), (5,), (6,), (5, 6)):
            expected = max(
                len(chosen) + len(anchors)
                for size in range(6)
                for chosen in combinations(range(5), size)
                if len(set(dict(graph.subgraph(chosen + anchors).degree()).values())) <= 1
            )
            self.assertEqual(maximum(graph, blocks, neighbours, anchors), expected)
        graph.remove_edge(0, 3)
        with self.assertRaises(ValueError):
            partition(graph, [3, 2])


if __name__ == "__main__":
    unittest.main()
