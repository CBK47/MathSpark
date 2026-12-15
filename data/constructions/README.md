# Construction blocks

`blocks.csv` lists every graph used as a building block in `trees/`, with its graph6, its cap (largest induced regular subgraph), and where it came from.

| Column | Meaning |
|---|---|
| `name` | The name used in the construction trees |
| `cap` | Largest induced regular subgraph |
| `profile_exact` | `True`: the full (size, degree) profile was computed by visiting every subset. `False`: the block is used through a safe over-approximation that relies only on its cap, which comes from that witness's own receipts in `../verification/` |
| `origin`, `credit` | Where the block came from and who to credit |

## Credit for blocks

Most blocks are small standard graphs (from the networkx graph atlas) or earlier MathSpark witnesses. Two are not ours:

- **`T20`** (20 vertices, cap 5) is the first graph in Dyson and McKay's published file `regsub_ge6.20some.g6` (graphs with no induced regular subgraph on 6 or more vertices).
- **`ba27df09b7ace`** (16 vertices, cap 4) is one of the 954 graphs in their file `regsub_ge5.16.g6`. The 12-vertex block `b7e8e4ad534d2` is an induced subgraph of it.

Both files are at [users.cecs.anu.edu.au/~bdm/data](https://users.cecs.anu.edu.au/~bdm/data/), from Dyson and McKay, [arXiv:2604.08215](https://arxiv.org/abs/2604.08215). The k = 14 and k = 16 witnesses in `../witnesses/`, and many of the large witnesses, contain copies of these blocks.

## Construction trees (`trees/`)

One JSON file per large witness. `tree` is the construction: `{"L": name}` is a block from `blocks.csv`, `{"C": node}` a complement, `{"S": [...]}` a join, `{"P": [...]}` a disjoint union, and `{"T": adj, "kids": [...]}` substitutes the children into a template (vertex a of the template is adjacent to b when bit b of `adj[a]` is set). `tree_text` is the same tree in compact form.

`build_tree.py` rebuilds a witness from its tree, byte for byte: `python3 build_tree.py trees/k19-n176.json` prints its graph6, and `python3 build_tree.py --check` rebuilds all 94 and compares their SHA-256 with `../witnesses/large/index.csv`. It needs only the Python standard library.

Method credit: building witnesses by substitution follows Dyson and McKay's Lemma 4.1.
