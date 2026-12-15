import MathSparkLean.Compose

/-!
# Ramsey lower bounds from lexicographic products

Reuses `MathSpark.lex` (the lexicographic product `G[K]`) from `Compose.lean`.

* `lex_cliqueFree`: if `G` has no `K_{m+1}` and `K` has no `K_{n+1}`, then `G[K]` has no
  `K_{mn+1}`.
* `compl_lex`: `(G[K])ᶜ = Gᶜ[Kᶜ]`, so the same bound holds for independent sets.
* `cliqueNum_lex`, `indepNum_lex`: `ω(G[K]) = ω(G) ω(K)` and `α(G[K]) = α(G) α(K)`.
* `RamseyLB s t N`: some graph on `N` vertices has no `K_s` and no independent `t`-set,
  that is, `R(s, t) > N`.
* `RamseyLB.lex`: `R(m+1, n+1) > N` and `R(m'+1, n'+1) > N'` give
  `R(mm'+1, nn'+1) > NN'`.
* `ramseyLB_paley17`: `R(4, 4) > 17` from the Paley graph on 17 vertices.
* `ramseyLB_pow`: `R(3^t+1, 3^t+1) > 17^t` for every `t`.
* `MultiRamseyLB`, `MultiRamseyLB.lex`: the same product for `k`-colourings.

The product construction is classical (Abbott's product for Ramsey numbers).
-/

namespace MathSpark

open Finset SimpleGraph

variable {V W : Type*}

/-- Two adjacent points of `G[K]` with different first coordinates lie over a `G`-edge. -/
lemma lex_adj_of_ne {G : SimpleGraph V} {K : SimpleGraph W} {p q : V × W}
    (h : (lex G K).Adj p q) (hne : p.1 ≠ q.1) : G.Adj p.1 q.1 :=
  h.resolve_right fun h' => hne h'.1

/-- Any clique of `G[K]` has at most `m n` points when every clique of `G` has at most `m`
and every clique of `K` at most `n`. -/
lemma card_le_of_isClique_lex {G : SimpleGraph V} {K : SimpleGraph W} {m n : ℕ}
    (hG : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ m)
    (hK : ∀ s : Finset W, K.IsClique (s : Set W) → s.card ≤ n)
    {S : Finset (V × W)} (hS : (lex G K).IsClique (S : Set (V × W))) : S.card ≤ m * n := by
  classical
  have h1 : S.card ≤ n * (S.image Prod.fst).card := by
    refine card_le_mul_card_image S n fun v _ => ?_
    rw [← card_fib]
    refine hK _ fun w hw w' hw' hne => ?_
    have hp := mem_fib.mp hw
    have hq := mem_fib.mp hw'
    have := hS hp hq (fun h => hne (congrArg Prod.snd h))
    exact this.resolve_left (fun h => G.loopless.irrefl _ h) |>.2
  have h2 : (S.image Prod.fst).card ≤ m := by
    refine hG _ fun v hv v' hv' hne => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv'
    exact lex_adj_of_ne (hS hp hq (fun h => hne (congrArg Prod.fst h))) hne
  calc S.card ≤ n * (S.image Prod.fst).card := h1
    _ ≤ n * m := Nat.mul_le_mul_left _ h2
    _ = m * n := Nat.mul_comm _ _

lemma card_le_of_cliqueFree {G : SimpleGraph V} {m : ℕ} (h : G.CliqueFree (m + 1))
    (s : Finset V) (hs : G.IsClique (s : Set V)) : s.card ≤ m := by
  by_contra hc
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (show m + 1 ≤ s.card by omega)
  exact h t ⟨hs.subset (by simpa using hts), ht⟩

/-- Clique part of the product bound. -/
theorem lex_cliqueFree {G : SimpleGraph V} {K : SimpleGraph W} {m n : ℕ}
    (hG : G.CliqueFree (m + 1)) (hK : K.CliqueFree (n + 1)) :
    (lex G K).CliqueFree (m * n + 1) := fun S hS => by
  have := card_le_of_isClique_lex (card_le_of_cliqueFree hG) (card_le_of_cliqueFree hK) hS.1
  rw [hS.2] at this
  omega

/-- The complement of a lexicographic product is the product of the complements. -/
theorem compl_lex (G : SimpleGraph V) (K : SimpleGraph W) : (lex G K)ᶜ = lex Gᶜ Kᶜ := by
  ext p q
  simp only [compl_adj, lex, ne_eq, Prod.ext_iff]
  by_cases h : p.1 = q.1
  · have : ¬ G.Adj p.1 q.1 := h ▸ G.loopless.irrefl _
    tauto
  · tauto

/-- Independence part of the product bound. -/
theorem lex_indepSetFree {G : SimpleGraph V} {K : SimpleGraph W} {m n : ℕ}
    (hG : G.IndepSetFree (m + 1)) (hK : K.IndepSetFree (n + 1)) :
    (lex G K).IndepSetFree (m * n + 1) := by
  rw [← cliqueFree_compl, compl_lex]
  exact lex_cliqueFree ((cliqueFree_compl _).mpr hG) ((cliqueFree_compl _).mpr hK)

/-! ### Clique and independence numbers -/

/-- A product of cliques is a clique of the product. -/
lemma isClique_lex_product {G : SimpleGraph V} {K : SimpleGraph W} {s : Finset V}
    {t : Finset W} (hs : G.IsClique (s : Set V)) (ht : K.IsClique (t : Set W)) :
    (lex G K).IsClique ((s ×ˢ t : Finset (V × W)) : Set (V × W)) := by
  intro p hp q hq hne
  simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
  by_cases h : p.1 = q.1
  · exact Or.inr ⟨h, ht hp.2 hq.2 fun h' => hne (Prod.ext h h')⟩
  · exact Or.inl (hs hp.1 hq.1 h)

theorem cliqueNum_lex [Finite V] [Finite W] (G : SimpleGraph V) (K : SimpleGraph W) :
    (lex G K).cliqueNum = G.cliqueNum * K.cliqueNum := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (lex G K).exists_isNClique_cliqueNum
    rw [← hS.2]
    exact card_le_of_isClique_lex (fun s hs => hs.card_le_cliqueNum)
      (fun s hs => hs.card_le_cliqueNum) hS.1
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨t, ht⟩ := K.exists_isNClique_cliqueNum
    have := (isClique_lex_product hs.1 ht.1).card_le_cliqueNum
    rwa [card_product, hs.2, ht.2] at this

theorem indepNum_lex [Finite V] [Finite W] (G : SimpleGraph V) (K : SimpleGraph W) :
    (lex G K).indepNum = G.indepNum * K.indepNum := by
  rw [← cliqueNum_compl, compl_lex, cliqueNum_lex, cliqueNum_compl, cliqueNum_compl]

/-! ### Two-colour Ramsey lower bounds -/

/-- `RamseyLB s t N`: some graph on `N` vertices has no `K_s` and no independent `t`-set,
that is, `R(s, t) > N`. -/
def RamseyLB (s t N : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin N), G.CliqueFree s ∧ G.IndepSetFree t

lemma cliqueFree_comap_equiv {V' : Type*} {G : SimpleGraph V} {n : ℕ} (e : V' ≃ V)
    (h : G.CliqueFree n) : (G.comap e.toEmbedding).CliqueFree n :=
  h.comap (Iso.comap e G).isContained

lemma compl_comap_equiv {V' : Type*} (G : SimpleGraph V) (e : V' ≃ V) :
    (G.comap e.toEmbedding)ᶜ = Gᶜ.comap e.toEmbedding := by
  ext u v
  simp [compl_adj, e.injective.ne_iff]

/-- Abbott's product: `R(m+1, n+1) > N` and `R(m'+1, n'+1) > N'` give
`R(mm'+1, nn'+1) > NN'`. -/
theorem RamseyLB.lex {m n N m' n' N' : ℕ} (h : RamseyLB (m + 1) (n + 1) N)
    (h' : RamseyLB (m' + 1) (n' + 1) N') : RamseyLB (m * m' + 1) (n * n' + 1) (N * N') := by
  obtain ⟨G, hG1, hG2⟩ := h
  obtain ⟨K, hK1, hK2⟩ := h'
  refine ⟨(MathSpark.lex G K).comap finProdFinEquiv.symm.toEmbedding,
    cliqueFree_comap_equiv _ (lex_cliqueFree hG1 hK1), ?_⟩
  rw [← cliqueFree_compl, compl_comap_equiv]
  exact cliqueFree_comap_equiv _ ((cliqueFree_compl _).mpr (lex_indepSetFree hG2 hK2))

/-- One vertex: `R(2, 2) > 1`. -/
lemma ramseyLB_two_two_one : RamseyLB (1 + 1) (1 + 1) 1 :=
  ⟨⊥, cliqueFree_of_card_lt (by simp), (cliqueFree_compl _).mp (cliqueFree_of_card_lt (by simp))⟩

/-! ### The Paley graph on 17 vertices -/

/-- A graph with no four pairwise adjacent vertices is `K_4`-free. -/
lemma cliqueFree_four_of {G : SimpleGraph V}
    (h : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → G.Adj c d →
      False) : G.CliqueFree 4 := by
  by_contra hc
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp hc
  have a : ∀ i j : Fin 4, i ≠ j → G.Adj (f i) (f j) := fun i j hij =>
    f.toHom.map_adj ((top_adj _ _).mpr hij)
  exact h _ _ _ _ (a 0 1 (by decide)) (a 0 2 (by decide)) (a 0 3 (by decide))
    (a 1 2 (by decide)) (a 1 3 (by decide)) (a 2 3 (by decide))

/-- The Paley graph on `ZMod 17`, written on `Fin 17`: `i ~ j` when `j - i` is a non-zero
square mod 17, that is, lies in `{1, 2, 4, 8, 9, 13, 15, 16}`. -/
def paley17 : SimpleGraph (Fin 17) :=
  SimpleGraph.fromRel fun i j => (j.val + 17 - i.val) % 17 ∈ [1, 2, 4, 8, 9, 13, 15, 16]

instance : DecidableRel paley17.Adj := fun i j => by unfold paley17; infer_instance

theorem paley17_cliqueFree : paley17.CliqueFree 4 :=
  cliqueFree_four_of (by decide +kernel)

theorem paley17_indepSetFree : paley17.IndepSetFree 4 :=
  (cliqueFree_compl _).mp (cliqueFree_four_of (by decide +kernel))

/-- `R(4, 4) > 17`. -/
theorem ramseyLB_paley17 : RamseyLB (3 + 1) (3 + 1) 17 :=
  ⟨paley17, paley17_cliqueFree, paley17_indepSetFree⟩

/-- The infinite family: `R(3^t + 1, 3^t + 1) > 17^t` for every `t`. -/
theorem ramseyLB_pow (t : ℕ) : RamseyLB (3 ^ t + 1) (3 ^ t + 1) (17 ^ t) := by
  induction t with
  | zero => simpa using ramseyLB_two_two_one
  | succ t ih =>
    simp only [pow_succ]
    exact ih.lex ramseyLB_paley17

/-- More generally, any base `R(m+1, n+1) > N` gives `R(m^t+1, n^t+1) > N^t`. -/
theorem RamseyLB.pow {m n N : ℕ} (h : RamseyLB (m + 1) (n + 1) N) (t : ℕ) :
    RamseyLB (m ^ t + 1) (n ^ t + 1) (N ^ t) := by
  induction t with
  | zero => simpa using ramseyLB_two_two_one
  | succ t ih =>
    simp only [pow_succ]
    exact ih.lex h

/-! ### Multicolour version -/

/-- `MultiRamseyLB s N`: the edges of `K_N` have a `k`-colouring, given as `k` graphs that
split every edge exactly once, whose colour-`i` graph has no `K_{s i}`; that is,
`R(s 0, ..., s (k-1)) > N`. -/
def MultiRamseyLB {k : ℕ} (s : Fin k → ℕ) (N : ℕ) : Prop :=
  ∃ G : Fin k → SimpleGraph (Fin N),
    (∀ u v, u ≠ v → ∃! i, (G i).Adj u v) ∧ ∀ i, (G i).CliqueFree (s i)

/-- The multicolour product: colour each pair of `G[K]` by the colour of its `G`-pair when
the first coordinates differ, and of its `K`-pair otherwise. -/
theorem MultiRamseyLB.lex {k : ℕ} {m n : Fin k → ℕ} {N N' : ℕ}
    (h : MultiRamseyLB (fun i => m i + 1) N) (h' : MultiRamseyLB (fun i => n i + 1) N') :
    MultiRamseyLB (fun i => m i * n i + 1) (N * N') := by
  obtain ⟨G, hG1, hG2⟩ := h
  obtain ⟨K, hK1, hK2⟩ := h'
  let e := (finProdFinEquiv (m := N) (n := N')).symm
  refine ⟨fun i => (MathSpark.lex (G i) (K i)).comap e.toEmbedding, fun u v huv => ?_,
    fun i => cliqueFree_comap_equiv _ (lex_cliqueFree (hG2 i) (hK2 i))⟩
  simp only [comap_adj, Equiv.coe_toEmbedding]
  have hne : e u ≠ e v := e.injective.ne huv
  by_cases h1 : (e u).1 = (e v).1
  · have h2 : (e u).2 ≠ (e v).2 := fun h2 => hne (Prod.ext h1 h2)
    obtain ⟨i, hi, hu⟩ := hK1 _ _ h2
    refine ⟨i, Or.inr ⟨h1, hi⟩, fun j hj => hu j ?_⟩
    rcases hj with hj | hj
    · exact absurd (h1 ▸ hj) ((G j).loopless.irrefl _)
    · exact hj.2
  · obtain ⟨i, hi, hu⟩ := hG1 _ _ h1
    exact ⟨i, Or.inl hi, fun j hj => hu j (lex_adj_of_ne hj h1)⟩

/-- One vertex, any number of colours: `R(2, ..., 2) > 1`. -/
lemma multiRamseyLB_one {k : ℕ} : MultiRamseyLB (fun _ : Fin k => 1 + 1) 1 :=
  ⟨fun _ => ⊥, fun u v huv => absurd (Subsingleton.elim u v) huv,
    fun _ => cliqueFree_of_card_lt (by simp)⟩

/-- Any multicolour base `R(m_i + 1)_i > N` gives `R(m_i^t + 1)_i > N^t`. -/
theorem MultiRamseyLB.pow {k : ℕ} {m : Fin k → ℕ} {N : ℕ}
    (h : MultiRamseyLB (fun i => m i + 1) N) (t : ℕ) :
    MultiRamseyLB (fun i => m i ^ t + 1) (N ^ t) := by
  induction t with
  | zero => simpa using multiRamseyLB_one
  | succ t ih =>
    simp only [pow_succ]
    exact ih.lex h

/-! ### `R(3, 3, 3) > 16` -/

/-- A graph with no three pairwise adjacent vertices is triangle-free. -/
lemma cliqueFree_three_of {G : SimpleGraph V}
    (h : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False) : G.CliqueFree 3 := by
  by_contra hc
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 3).mp hc
  have a : ∀ i j : Fin 3, i ≠ j → G.Adj (f i) (f j) := fun i j hij =>
    f.toHom.map_adj ((top_adj _ _).mpr hij)
  exact h _ _ _ (a 0 1 (by decide)) (a 0 2 (by decide)) (a 1 2 (by decide))

/-- Discrete logarithm mod 3 in `GF(16)` (built from `x^4 + x + 1`, generator `x`), with
field elements written as 4-bit numbers; entry 0 is unused. -/
def gf16Log3 : List (Fin 3) := [0, 0, 1, 1, 2, 2, 2, 1, 0, 2, 0, 1, 0, 1, 2, 0]

/-- The colour of the pair `{i, j}`: the cubic residue class of `i + j = i xor j`. -/
def col16 (i j : Fin 16) : Fin 3 := gf16Log3.getD (i.val ^^^ j.val) 0

lemma col16_comm (i j : Fin 16) : col16 i j = col16 j i := by
  unfold col16; rw [Nat.xor_comm]

/-- The colour-`k` graph of the cubic residue colouring of `K_16`. -/
def gg16 (k : Fin 3) : SimpleGraph (Fin 16) :=
  SimpleGraph.fromRel fun i j => col16 i j = k

instance (k : Fin 3) : DecidableRel (gg16 k).Adj := fun i j => by unfold gg16; infer_instance

lemma gg16_adj {k : Fin 3} {i j : Fin 16} : (gg16 k).Adj i j ↔ i ≠ j ∧ col16 i j = k := by
  simp only [gg16, fromRel_adj, col16_comm j i, or_self]

/-- `R(3, 3, 3) > 16`: the colouring of `K_16` by cubic residue classes of `GF(16)` has no
monochromatic triangle. -/
theorem multiRamseyLB_three_three_three : MultiRamseyLB (fun _ : Fin 3 => 2 + 1) 16 := by
  refine ⟨gg16, fun u v huv => ⟨col16 u v, gg16_adj.mpr ⟨huv, rfl⟩,
    fun j hj => (gg16_adj.mp hj).2.symm⟩, fun k => cliqueFree_three_of ?_⟩
  revert k
  decide +kernel

/-- The three-colour family: `R(2^t + 1, 2^t + 1, 2^t + 1) > 16^t` for every `t`. -/
theorem multiRamseyLB_three_pow (t : ℕ) :
    MultiRamseyLB (fun _ : Fin 3 => 2 ^ t + 1) (16 ^ t) :=
  multiRamseyLB_three_three_three.pow t

end MathSpark
