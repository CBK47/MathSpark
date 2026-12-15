# MathSpark-Lean: G(7) ≥ 32, and more, in Lean 4

A Lean 4 + Mathlib proof that **G(7) ≥ 32** for Erdős problem #82, from one explicit 31-vertex graph, plus kernel-checked G(8) ≥ 37, G(9) ≥ 43 and G(10) ≥ 45 and the general facts that G is finite, monotone and at least k (see General results). The kernel checks every step: no `sorry`, no `native_decide`, no extra axioms.

G(k) is the least m such that every graph on m vertices has an induced regular subgraph on at least k vertices. One graph on 31 vertices with no induced regular subgraph on 7 or more vertices is enough to show G(7) ≥ 32.

The witness is the 31-vertex graph MathSpark found on 16 October 2026 (see Credit). This repository machine-checks that graph and the witnesses below. It makes no novelty or priority claim for any of the bounds or for the general results, which are standard.

## Theorems (definitions in `MathSparkLean/Spec.lean`, G(7) results in `MathSparkLean/Main.lean`)

```lean
def IsRegularInduced (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ d : ℕ, ∀ v ∈ S, (S.filter (G.Adj v)).card = d          -- classical decidability

def ErdosProp (k m : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), k ≤ S.card ∧ IsRegularInduced G S

noncomputable def erdosG (k : ℕ) : ℕ∞ := ⨅ (m : ℕ) (_ : ErdosProp k m), (m : ℕ∞)

theorem witness_noRegular (S : Finset (Fin 31)) (hS : 7 ≤ S.card) : ¬ IsRegularInduced W S
theorem erdosProp_seven_le {m : ℕ} (h : ErdosProp 7 m) : 32 ≤ m      -- main theorem
theorem erdosG_seven_ge : (32 : ℕ∞) ≤ erdosG 7
theorem witness_compl_noRegular (S : Finset (Fin 31)) (hS : 7 ≤ S.card) : ¬ IsRegularInduced Wᶜ S
```

- `erdosG` takes values in `ℕ∞`, so `erdosG_seven_ge` holds without first proving that some m works; `erdosG_lt_top` in `Theory.lean` proves that separately, via Ramsey's theorem. Read `erdosProp_seven_le` as the main statement.
- `ErdosProp.mono` (monotonicity in m) turns the single 31-vertex witness into the bound for every m ≤ 31.
- `IsRegularInduced.compl`: regularity of an induced subgraph survives taking the complement graph (degree d becomes |S| − 1 − d). This is the fact behind MathSpark keying graph classes by "the smaller of the canonical form and its complement's", and it makes Wᶜ a second witness.

## The witness

`witness.g6` (graph6, 31 vertices, 225 edges, degrees 3 to 23):

```
^??A_a?H?G`EGEAH@Cicg@EkGdac@wGV[CZZ\oxqc~e@Cl~GAr~DV|ztlZ~j|]|zu{N]|r{l~wew|ZW
```

This is the original 31-vertex witness. It was found by MathSpark's parallel-tempering search (a run of about 15 minutes, starting from the 30-vertex witness g7-30v-035). It is byte-identical to `../witnesses/k7-n31.g6` (SHA-256 `e3849af7d21ad19a…`).

The theorem is about the Lean literal `adjPacked` in `MathSparkLean/Witness.lean`, not about the graph6 string itself. `scripts/gen_witness.py` builds that literal from `witness.g6` using networkx's graph6 decoder. That decoder is separate from the C parser used for the independent check, and the two produce identical adjacency rows.

## Trust level

**Kernel-checked.** Every evaluation is done with `decide +kernel`. Nothing uses `native_decide`, `Lean.ofReduceBool` or `implemented_by` in a proof. The `implemented_by` twins in `Checker.lean` only make `#eval` and the generator script work, and the kernel never sees them. To confirm:

```bash
lake env lean scripts/Axioms.lean
```

This should list only `propext`, `Classical.choice` and `Quot.sound` for each theorem.

`scripts/Axioms.lean` also covers the generic bounds and the theory results.

The trusted base is the Lean 4 kernel (v4.37.0-rc2), Mathlib's definitions of `SimpleGraph`, `Finset` and `ℕ∞`, and the four definitions above.

## How the proof works

1. **Checker** (`Checker.lean`). This is a branch-and-bound search written in plain `Nat`/`Bool` code over 31-bit masks, so the kernel can run it with its built-in GMP arithmetic. For each degree d, `search` explores sets S with `inc ⊆ S ⊆ avail`. It prunes when |avail| < 7 or when some included v has `deg(v, inc) > d` or `deg(v, avail) < d`. Otherwise it branches on one vertex. Bits are counted with a 256-entry lookup table, and loops use `Nat.rec` directly (much faster in the kernel than structural recursion).
2. **Soundness** (`Soundness.lean`). `search_sound` proves that a `true` result rules out every admissible d-regular S with at least 7 vertices. The proof holds whichever vertex the heuristic `pick` branches on, so the heuristic needs no proof. The bridge lemmas are `popc n m = #{j : Fin n | m.testBit j}` and `pc31 = popc 31` (the latter uses a table lemma checked by `decide` for all 256 bytes).
3. **Evaluation** (`Deg/D00.lean` … `Deg/D31.lean`). Any d-regular S has d ≤ 31, so the proof checks d = 0, …, 31. The full search has 424,054 nodes. The kernel's cache grows with each declaration (12.7k nodes used about 3.6 GB), so `scripts/GenDegrees.lean` cuts each degree's tree into subtrees of at most 4,000 nodes. Each subtree is its own `decide +kernel` theorem, and `search_split` joins them back together. Lake builds the degree files in parallel.

## Reproduce

```bash
# toolchain (no admin rights needed)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
cd MathSpark-Lean
lake exe cache get        # Mathlib build cache
lake build                # G(7) alone: 3 min 49 s wall; everything: about 2 hours wall, 14 CPU-hours (M5 MacBook Pro, 10 cores, 32 GB)
lake env lean scripts/Axioms.lean
```

To regenerate the inputs (optional; both outputs are included; the first script needs Python with networkx):

```bash
python3 scripts/gen_witness.py witness.g6 > MathSparkLean/Witness.lean
lake env lean --run scripts/GenDegrees.lean
```

Independent check outside Lean (6 Dec 2026): a plain C program walked all 2^31 subsets in Gray-code order, kept every vertex's in-set degree up to date, and found no regular induced subgraph on 7 or more vertices (about 25 s per graph). The same program counts K10 correctly (176 subsets) and finds regular sets in random graphs. A separate C branch-and-bound search gives the same node count as the Lean checker run through `#eval`: 424,003 nodes for d ≤ 30, plus 51 for d = 31, giving the 424,054 nodes the kernel checks. The graph was also checked exhaustively on 16 October 2026 (`../verification/k7-n31.json`).

## Credit

- **Paul Dyson and Brendan McKay**, arXiv:2604.08215v3: the problem setting (their N_{≥k}), G(7) ≥ 30, the delete-a-vertex, re-add-a-vertex method for generating further witnesses, and much of the context for this work.
- **Connor Bridgeland-Knowles (MathSpark, AI-assisted search)**: the 30-vertex witness for G(7) ≥ 31 (10 October 2026) and the 31-vertex witness used here for G(7) ≥ 32 (16 October 2026).
- **Connor Bridgeland-Knowles (MathSpark)**: the 36-, 42- and 44-vertex witnesses for G(8) ≥ 37, G(9) ≥ 43 and G(10) ≥ 45, from October 2026.
- The Lean formalisation was AI-assisted (Claude), and no human has reviewed it yet.

## General results

### A generic checker: G(8) ≥ 37, G(9) ≥ 43, G(10) ≥ 45 (`MathSparkLean/Bounds.lean`)

```lean
theorem erdosG_eight_ge : (37 : ℕ∞) ≤ erdosG 8
theorem erdosG_nine_ge  : (43 : ℕ∞) ≤ erdosG 9
theorem erdosG_ten_ge   : (45 : ℕ∞) ≤ erdosG 10
theorem erdosG_seven_ge' : (32 : ℕ∞) ≤ erdosG 7   -- same graph as above, rechecked generically
```

`MathSparkLean/Gen/` works for any graph on n ≤ 64 vertices and any k (certificates store each branch vertex in 6 bits, so 64 is a limit of the Lean replay as well as the generator):

- `Gen/Checker.lean`: for a fixed size s and degree d, a branch-and-bound search over `inc ⊆ S ⊆ avail`. It prunes when some included vertex cannot still get exactly d neighbours and s − 1 − d non-neighbours inside S.
- `Gen/Soundness.lean` and `Gen/Final.lean`: if the search passes for every k ≤ s ≤ n and d < s, the graph has no induced regular subgraph on k or more vertices, so `ErdosProp k m → n + 1 ≤ m`.
- `scripts/gencert.c` chooses the branching vertices and writes them into each leaf theorem as a certificate (6 bits per branch). The kernel replays the certificate with `decide +kernel`. Soundness does not depend on the certificate: a bad one only makes the build fail.
- `scripts/gen_all.sh` regenerates everything from `witnesses/*.g6`.

Witnesses (graph6), all found by MathSpark's search in October 2026: the 36-vertex graph by 10 October and the 42- and 44-vertex graphs by 12 October (first-commit dates are in `../PROVENANCE.md`). Each was also checked exhaustively outside Lean at the time. No claim is made that these are records or first published bounds; arXiv:2604.08215v3 gives no bounds for k = 8, 9 or 10.

| Bound | File | Graph6 |
|---|---|---|
| G(8) ≥ 37 | `witnesses/g8_n36.g6` (36 vertices, 316 edges) | `cBxpWGTdBmkRDBD]eRB||DE??QOgOfSqri[~GEdcgzj_EH?~F^[\]}R|PAHPH~~}YdCY|uuRzSyZznx?ucunv[B~r?EcaPoPurZX@nJKnc` |
| G(9) ≥ 43 | `witnesses/g9_n42.g6` (42 vertices, 439 edges) | `ieal?G@PcHw?jU_UsOF}}sE??WP?Cfapmu|R{]ChKuB^uR^H~t\xe}z@uBMXKvj}Vmu^zvYpv}hsrevZqT]~lQBnWgQCadDKSf^H_aGHyKtDvXyw~UfXJk_pSMguOGwRiNA@r~^z}QcoVj\Aw` |
| G(10) ≥ 45 | `witnesses/g10_n44.g6` (44 vertices, 466 edges) | `kSBTD?@^TGgBKFgS_oV]vWA_?WPCcfe{zc|zWAao{jjuaQlBAczJMu~dBOKdl|zmXyr]DcZ^|\n{fnt|eFUk]ST~|?E_a_d@kl~Jc?IL??WFg@|G|ueWEwCqUEW]?G_rme?~EyZVzveU~zuzj|{reZcXSUwWLVG` |

Search sizes: about 2.6 million nodes for G(8), 10.6 million for G(9) and 22 million for G(10), split into 1,329, 4,276 and 8,080 leaf theorems of at most 6,000 nodes each. Building the G(8), G(9) and G(10) proofs took 1 h 49 min wall time and about 14 CPU-hours on the M5 MacBook Pro (10 cores, 32 GB; about 2 GB per Lean process when sampled). `lake build` builds everything; with a warm cache, only changed files rebuild.

### Theory (`MathSparkLean/Theory.lean`)

```lean
theorem ramsey ...                      -- R(s+1, t+1) ≤ (s+t).choose s, proved from scratch
theorem erdosProp_choose (k : ℕ) : ErdosProp (k + 1) ((2 * k).choose k)
theorem erdosG_le_choose (k : ℕ) : erdosG (k + 1) ≤ ((2 * k).choose k : ℕ)
theorem erdosG_lt_top (k : ℕ) : erdosG k < ⊤        -- G(k) is finite
theorem erdosG_mono {k k' : ℕ} (hk : k' ≤ k) : erdosG k' ≤ erdosG k
theorem erdosG_ge_self (k : ℕ) : (k : ℕ∞) ≤ erdosG k
```

A clique or an independent set is a regular induced subgraph, so Ramsey's theorem bounds G. This gives, for example, 32 ≤ G(7) ≤ 924 and 45 ≤ G(10) ≤ 48,620 in Lean. The upper bounds are weak; they show only that G is finite.

Small values, not formalised: G(1) = 1, G(2) = 2, G(3) = 5 and G(4) = 7 are due to Fajtlowicz et al. (as cited in arXiv:2604.08215v3). A scratch exhaustive search agreed; it is not included here.

### Composition and infinite families (`Compose.lean`, `Substitution.lean`, `Folklore.lean`, `Families*.lean`, `Mixed.lean`, `P4*.lean`, `Mult/`, `G18.lean`)

These are general results about building larger witnesses from smaller ones. The method is Dyson and McKay's (arXiv:2604.08215v3, Lemma 4.1); the files make it machine-checked and reusable. All of it is standard or folklore, and no novelty is claimed.

- **Substitution** (`Substitution.lean`, `Compose.lean`): `capLE_subst` bounds the largest induced regular subgraph of a graph built by substituting graphs into the vertices of another (a modular decomposition), from the (size, degree) profiles of the parts. `isRegularInduced_lex_iff` and `lex_numbers` are the lexicographic-product special case.
- **Multipliers** (`Compose.lean`, `Families.lean`, `FamiliesH8.lean`, `Mult/`): if cap(H[K]) ≤ ρ·cap(K) for every K, iterating H gives a family of bounds. Proved instances: `erdosG_bull_pow` (G(3^t + 1) ≥ 5^t + 1, from the bull), `erdosG_H8_pow` (G(4^t + 1) ≥ 8^t + 1, from an 8-vertex graph), and `erdosG_mixed` (G(3^a·4^b + 1) ≥ 5^a·8^b + 1). `scripts/genmult.py` writes the certificate for a new multiplier graph; a false ρ makes the build fail.
- **P4 tower** (`P4Tower.lean`, `P4Cert.lean`): `erdosG_P4_tower` for iterated substitution into P4, and `erdosG_twentythree_ge_P4`: G(23) ≥ 257.
- **Folklore** (`Folklore.lean`): cap(Gᶜ) = cap(G); a graph with cap ≤ c has no clique or independent set of size c + 1; and `cor_B`: if H has cap ≤ c, clique number ≤ a and independence number ≤ b, then adding dominating and isolated vertices gives G(c + 1) ≥ |H| + (c − a) + (c − b) + 1.
- **G(18) ≥ 159** (`G18.lean`): a 156-vertex graph built by substitution from P4 and the 31-vertex witness, with `cor_B` on top. This is larger than the k = 16 table entry and is proved entirely in Lean.

These files are not in the default build target. Build them with `lake build MathSparkLean.FamiliesAxioms MathSparkLean.G18 MathSparkLean.P4Cert MathSparkLean.Mixed`. `FamiliesAxioms.lean` imports these modules and prints the axioms each theorem uses (`lake env lean MathSparkLean/FamiliesAxioms.lean`).

## What else could be formalised

| Item | Effort | Note |
|---|---|---|
| More 31-vertex witnesses | Small: rerun the two generators, about 20 to 30 CPU-minutes per graph | Adds no new mathematics. One witness proves the bound. |
| G(3) = 5 and G(4) = 7 | Small | Lower bounds: rerun the generic checker on a 4- and a 6-vertex witness. Upper bounds need a search over all graphs on 5 and 7 vertices, up to isomorphism. |
| G(7) ≥ 30 and G(7) ≥ 31 | None | Already follows from `erdosProp_seven_le`. The 30-vertex witness from 10 October could also be checked directly, for about 10 CPU-minutes. |
| A Mathlib-style version (`(G.induce S).IsRegularOfDegree d`) | Small | An equivalence lemma with `IsRegularInduced` |
| "None of the 2,278,262 tested n=31 classes extends to 32 vertices" | Large | Each class needs an unsatisfiability certificate (an LRAT proof checked in Lean, or a search like this one). It would still only be evidence about G(7) = 32, not a proof of it. |
| G(7) ≤ 32 (that is, G(7) = 32) | Out of reach | Open: it would need a proof that every 32-vertex graph has an induced regular subgraph on 7 or more vertices. |
