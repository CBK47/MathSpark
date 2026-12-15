# How the witnesses were found

This note explains the search in `search/regular_induced.py` for anyone who wants to reproduce or adapt it. The individual techniques are standard (simulated annealing and parallel tempering with incremental cost updates, as in Ramsey colouring searches); what made it fast enough was how the cost is updated.

## The cost

For a graph on m vertices and a target k, the cost is the number of vertex subsets S with |S| ≥ k whose induced subgraph is regular. A witness is a graph with cost 0.

Counting all subsets is far too slow, so the count is done per (size s, degree r) with a constraint-propagating depth-first search. Vertices are decided one at a time as in or out of S. An included vertex must end with exactly r neighbours and s − 1 − r non-neighbours inside S, so once a vertex has used up its neighbours, its remaining undecided neighbours are forced out, and so on. Branches die early, much like an r-core peel.

## Incremental updates

A move flips one pair uv (adds or removes the edge). Only subsets containing both u and v can change status, so the change in cost is

count(S ∋ u, v, after the flip) − count(S ∋ u, v, before the flip),

and both counts start with u and v already included, which prunes hard. Near the witnesses found, a before-and-after pair took a median of about 10 ms on a laptop at 42 vertices and 16 ms at 44.

Two more things keep bad states cheap:

- **Capped counts.** Each count stops at a cap (20,000 by default). A state with thousands of regular subgraphs is clearly bad; knowing exactly how bad isn't worth the time.
- **Full recounts** happen only when a chain finds a new best and at the end of each batch, to correct drift from the capped deltas.

## Parallel tempering

Several chains (one per thread) run at temperatures from about 0.3 to 4.0 in cost units. Cold chains mostly keep improvements; hot chains also accept worse moves. Neighbouring chains swap graphs from time to time, which lets a stuck cold chain pick up a graph that the hot chains moved somewhere new. A chain that goes 200 batches without a new best restarts.

## Growing the graph

To go from m to m + 1 vertices, a vertex is added to a known witness and the search restarts with **every** edge free to change, old edges included. Exhaustive one-vertex extension (try every neighbourhood of the new vertex, keep the rest fixed) is a strict subset of this, and for k = 7 it has failed on every 31-vertex graph tried (see `NEGATIVE-RESULTS.md`). The 31-vertex witness came from a 15-minute run starting at a 30-vertex witness plus one vertex.

## Checking

The search is never trusted. Every witness here was rechecked by programs written separately from it:

- `checkers/cpu/regcheck.c` visits all 2^m subsets in Gray-code order, keeping each vertex's in-set degree up to date, and tests regularity two ways.
- `checkers/gpu/` is an independent CUDA enumerator, cross-checked against the CPU checker on 79 graphs.
- `checkers/bnb/capbb.c` computes the exact largest induced regular subgraph by branch and bound (up to 64 vertices).
- `lean/` replays branch-and-bound certificates in the Lean kernel for four of the bounds.

## Larger k

For k ≥ 11 the graphs are built rather than searched: smaller witnesses are substituted into the vertices of a small graph (lexicographic products and module swaps, after Dyson and McKay's Lemma 4.1). Their largest induced regular subgraph comes from the exact (size, degree) profiles of the pieces. `lean/README.md` lists the general substitution results that are proved in Lean.
