import MathSparkLean.RamseyProduct


/-!
# Folklore cap lemmas: complements, cliques, and one-vertex extensions

All of this is folklore; no novelty is claimed. Corollaries A and B are the regular-subgraph
analogue of `R(s, t) ≥ R(s - 1, t) + 1`.

* `capLE_compl_iff`: `cap(Gᶜ) = cap(G)`.
* `CapLE.cliqueFree`, `CapLE.indepSetFree`: `cap ≥ max(ω, α)`.
* `erdosProp_of_ramsey`: `G(k) ≤ R(k, k)`, in relational form.
* `capLE_cone` (P5(a)), `capLE_addIsolated` (P5(b)).
* `cor_A`: on `G(k) - 1` vertices, cap `≤ k - 1` forces `ω = α = k - 1`.
* `cor_B`: `G(k₂) ≥ |H| + (k₂ - 1 - ω) + (k₂ - 1 - α) + 1`.
-/

namespace MathSpark

open Finset

variable {V : Type*}

/-! ## Complements and homogeneous sets -/

theorem capLE_compl_iff {G : SimpleGraph V} {c : ℕ} : CapLE Gᶜ c ↔ CapLE G c := by
  unfold CapLE
  simp only [isRegularInduced_compl_iff]

lemma IsRegularInduced.of_isClique {G : SimpleGraph V} {s : Finset V} (h : G.IsClique (s : Set V)) :
    IsRegularInduced G s := by
  classical
  exact isRegularInduced_of_clique G fun x hx y hy hxy => h hx hy hxy

/-- `ω(G) ≤ cap(G)`. -/
theorem CapLE.cliqueFree {G : SimpleGraph V} {c : ℕ} (h : CapLE G c) : G.CliqueFree (c + 1) := by
  intro s hs
  have := h s (IsRegularInduced.of_isClique hs.isClique)
  rw [hs.card_eq] at this
  omega

/-- `α(G) ≤ cap(G)`. -/
theorem CapLE.indepSetFree {G : SimpleGraph V} {c : ℕ} (h : CapLE G c) :
    G.IndepSetFree (c + 1) := by
  rw [← SimpleGraph.cliqueFree_compl]
  exact (capLE_compl_iff.mpr h).cliqueFree

/-- `G(k) ≤ R(k, k)`: if every graph on `n` vertices has a `k`-clique or an independent
`k`-set, then every such graph has an induced regular subgraph on `k` vertices. -/
theorem erdosProp_of_ramsey {k n : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), (∃ s, G.IsNClique k s) ∨ ∃ s, G.IsNIndepSet k s) :
    ErdosProp k n := by
  intro G
  rcases h G with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact ⟨s, hs.card_eq.ge, IsRegularInduced.of_isClique hs.isClique⟩
  · rw [← SimpleGraph.isNClique_compl] at hs
    exact ⟨s, hs.card_eq.ge, isRegularInduced_compl_iff.mp (IsRegularInduced.of_isClique hs.isClique)⟩

/-- A clique of `H` with at least `m` vertices contradicts `H.CliqueFree m`. -/
lemma cliqueFree_card_lt {H : SimpleGraph V} {m : ℕ} (h : H.CliqueFree m) {t : Finset V}
    (ht : H.IsClique (t : Set V)) : t.card < m := by
  by_contra hle
  push Not at hle
  obtain ⟨u, hut, hu⟩ := exists_subset_card_eq hle
  exact h u ⟨ht.subset (by exact_mod_cast hut), hu⟩

/-! ## Adding a dominating vertex -/

/-- `cone H`: `H` plus a new vertex `none` adjacent to every vertex of `H`. -/
def cone (H : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => H.Adj u v
    | none, some _ => True
    | some _, none => True
    | none, none => False
  symm := ⟨by
    intro a b
    cases a <;> cases b <;> simp [H.adj_comm]⟩
  loopless := ⟨by
    intro a
    cases a <;> simp⟩

@[simp] lemma cone_adj_some_some {H : SimpleGraph V} {u v : V} :
    (cone H).Adj (some u) (some v) ↔ H.Adj u v := Iff.rfl
@[simp] lemma cone_adj_none_some {H : SimpleGraph V} {v : V} : (cone H).Adj none (some v) :=
  trivial
@[simp] lemma cone_adj_some_none {H : SimpleGraph V} {v : V} : (cone H).Adj (some v) none :=
  trivial
@[simp] lemma not_cone_adj_none_none {H : SimpleGraph V} : ¬ (cone H).Adj none none := id

lemma cone_comap_some (H : SimpleGraph V) : (cone H).comap Function.Embedding.some = H := by
  ext u v; rfl

/-- Regularity in a graph pulls back along an injective map. -/
lemma IsRegularInduced.comap {W : Type*} {G : SimpleGraph W} (f : V ↪ W) {T : Finset V}
    (h : IsRegularInduced G (T.map f)) : IsRegularInduced (G.comap f) T := by
  classical
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun v hv => ?_⟩
  rw [← hd (f v) (mem_map_of_mem f hv), filter_map, card_map]
  congr 1

/-- A regular set through `none` in `cone H` is a clique. -/
lemma cone_isClique_of_regular {H : SimpleGraph V} {S : Finset (Option V)}
    (hS : IsRegularInduced (cone H) S) (hn : none ∈ S) : (cone H).IsClique (S : Set (Option V)) := by
  classical
  obtain ⟨d, hd⟩ := hS
  have hnone : S.filter ((cone H).Adj none) = S.erase none := by
    ext a; cases a <;> simp
  have hdn : d = S.card - 1 := by
    rw [← hd none hn]; convert congrArg card hnone using 2; rw [card_erase_of_mem hn]
  intro v hv w hw hvw
  have hv' : v ∈ S := hv
  have hw' : w ∈ S := hw
  have hfil : S.filter ((cone H).Adj v) = S.erase v := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rw [mem_filter] at hx
      exact mem_erase.mpr ⟨((cone H).ne_of_adj hx.2).symm, hx.1⟩
    · rw [card_erase_of_mem hv', hd v hv', hdn]
  have : w ∈ S.filter ((cone H).Adj v) := by
    rw [hfil]; exact mem_erase.mpr ⟨Ne.symm hvw, hw'⟩
  exact (mem_filter.mp this).2

/-- **P5(a).** If `cap(H) ≤ c` and `ω(H) < c`, then `cap(cone H) ≤ c`. -/
theorem capLE_cone {H : SimpleGraph V} {c : ℕ} (hcap : CapLE H c) (hω : H.CliqueFree c) :
    CapLE (cone H) c := by
  classical
  intro S hS
  by_cases hn : none ∈ S
  · have hcl := cone_isClique_of_regular hS hn
    have hT : H.IsClique (S.eraseNone : Set V) := by
      intro u hu v hv huv
      have hu' : some u ∈ S := mem_eraseNone.mp hu
      have hv' : some v ∈ S := mem_eraseNone.mp hv
      exact hcl hu' hv' (by simpa using huv)
    have := cliqueFree_card_lt hω hT
    rw [card_eraseNone_of_mem hn] at this
    omega
  · have hmap : S.eraseNone.map Function.Embedding.some = S := by
      rw [map_some_eraseNone, erase_eq_of_notMem hn]
    have hreg : IsRegularInduced H S.eraseNone := by
      rw [← cone_comap_some H]
      have hS' : IsRegularInduced (cone H) (S.eraseNone.map Function.Embedding.some) := by
        rw [hmap]; exact hS
      exact IsRegularInduced.comap _ hS'
    have := hcap _ hreg
    rwa [card_eraseNone_of_notMem hn] at this

/-! ## Adding an isolated vertex -/

/-- `addIsolated H`: `H` plus a new isolated vertex `none`. -/
def addIsolated (H : SimpleGraph V) : SimpleGraph (Option V) := (cone Hᶜ)ᶜ

@[simp] lemma addIsolated_adj_some_some {H : SimpleGraph V} {u v : V} :
    (addIsolated H).Adj (some u) (some v) ↔ H.Adj u v := by
  by_cases h : u = v
  · subst h; simp [addIsolated]
  · simp [addIsolated, SimpleGraph.compl_adj, h]

@[simp] lemma not_addIsolated_adj_none {H : SimpleGraph V} {a : Option V} :
    ¬ (addIsolated H).Adj none a := by
  cases a <;> simp [addIsolated, SimpleGraph.compl_adj]

/-- **P5(b).** If `cap(H) ≤ c` and `α(H) < c`, then `cap(addIsolated H) ≤ c`. -/
theorem capLE_addIsolated {H : SimpleGraph V} {c : ℕ} (hcap : CapLE H c)
    (hα : H.IndepSetFree c) : CapLE (addIsolated H) c :=
  capLE_compl_iff.mpr
    (capLE_cone (capLE_compl_iff.mpr hcap) ((SimpleGraph.cliqueFree_compl _).mpr hα))

/-! ## Corollary A -/

/-- **Corollary A.** If every graph on `n + 1` vertices has an induced regular subgraph on
`c + 1` vertices (so `n + 1 ≥ G(c + 1)`), then every graph on `n` vertices with cap at most
`c` has a `c`-clique and an independent `c`-set; with `CapLE.cliqueFree` and
`CapLE.indepSetFree`, `ω = α = c`. Taking `n + 1 = G(c + 1)` gives the extremal case. -/
theorem cor_A {c n : ℕ} (hE : ErdosProp (c + 1) (n + 1)) {H : SimpleGraph (Fin n)}
    (hH : CapLE H c) : ¬ H.CliqueFree c ∧ ¬ H.IndepSetFree c := by
  refine ⟨fun hω => ?_, fun hα => ?_⟩
  · exact not_erdosProp_iff.mpr ⟨_, (capLE_cone hH hω).comap (finSuccEquiv n)⟩ hE
  · exact not_erdosProp_iff.mpr ⟨_, (capLE_addIsolated hH hα).comap (finSuccEquiv n)⟩ hE

/-! ## Corollary B -/

/-- A graph on `Fin n` with cap `≤ c`, `ω ≤ a` and `α ≤ b`. -/
def Good (n c a b : ℕ) : Prop :=
  ∃ H : SimpleGraph (Fin n), CapLE H c ∧ H.CliqueFree (a + 1) ∧ H.IndepSetFree (b + 1)

lemma Good.of_type [Fintype V] {H : SimpleGraph V} {c a b : ℕ} (hc : CapLE H c)
    (ha : H.CliqueFree (a + 1)) (hb : H.IndepSetFree (b + 1)) :
    Good (Fintype.card V) c a b := by
  let e := (Fintype.equivFin V).symm
  refine ⟨_, hc.comap e, cliqueFree_comap_equiv e ha, ?_⟩
  rw [← SimpleGraph.cliqueFree_compl, compl_comap_equiv]
  exact cliqueFree_comap_equiv e ((SimpleGraph.cliqueFree_compl _).mpr hb)

lemma Good.symm {n c a b : ℕ} (h : Good n c a b) : Good n c b a := by
  obtain ⟨H, hc, ha, hb⟩ := h
  exact ⟨Hᶜ, capLE_compl_iff.mpr hc, (SimpleGraph.cliqueFree_compl _).mpr hb,
    (SimpleGraph.indepSetFree_compl _).mpr ha⟩

/-- One dominating vertex: `ω` goes up by at most one; `α` stays put as long as `α ≥ 1`. -/
lemma Good.step {n c a b : ℕ} (h : Good n c a b) (hac : a + 1 ≤ c) (hb : 1 ≤ b) :
    Good (n + 1) c (a + 1) b := by
  classical
  obtain ⟨H, hc, ha, hbH⟩ := h
  have hC : CapLE (cone H) c := capLE_cone hc (ha.mono hac)
  have hω : (cone H).CliqueFree (a + 1 + 1) := by
    intro s hs
    have hT : H.IsClique (s.eraseNone : Set (Fin n)) := by
      intro u hu v hv huv
      exact hs.isClique (mem_eraseNone.mp hu) (mem_eraseNone.mp hv) (by simpa using huv)
    have := cliqueFree_card_lt ha hT
    have h2 : s.card ≤ s.eraseNone.card + 1 := by
      by_cases hn : none ∈ s
      · rw [card_eraseNone_of_mem hn]; omega
      · rw [card_eraseNone_of_notMem hn]; omega
    rw [hs.card_eq] at h2
    omega
  have hα : (cone H).IndepSetFree (b + 1) := by
    intro s hs
    have hn : none ∉ s := by
      intro hn
      have : 1 < s.card := by rw [hs.card_eq]; omega
      obtain ⟨x, hx, hxn⟩ := exists_mem_ne this none
      rcases x with _ | v
      · exact hxn rfl
      · exact hs.isIndepSet hn hx (by simp) (by simp)
    have hT : H.IsIndepSet (s.eraseNone : Set (Fin n)) := by
      intro u hu v hv huv
      exact hs.isIndepSet (mem_eraseNone.mp hu) (mem_eraseNone.mp hv) (by simpa using huv)
    refine hbH s.eraseNone ⟨hT, ?_⟩
    rw [card_eraseNone_of_notMem hn, hs.card_eq]
  let e := finSuccEquiv n
  refine ⟨_, hC.comap e, cliqueFree_comap_equiv e hω, ?_⟩
  rw [← SimpleGraph.cliqueFree_compl, compl_comap_equiv]
  exact cliqueFree_comap_equiv e ((SimpleGraph.cliqueFree_compl _).mpr hα)

lemma Good.steps {c b : ℕ} (hb : 1 ≤ b) :
    ∀ j n a, a + j ≤ c → Good n c a b → Good (n + j) c (a + j) b := by
  intro j
  induction j with
  | zero => intro n a _ h; simpa using h
  | succ j ih =>
    intro n a hj h
    have := ih (n + 1) (a + 1) (by omega) (h.step (by omega) hb)
    rwa [show n + 1 + j = n + (j + 1) by omega, show a + 1 + j = a + (j + 1) by omega] at this

lemma Good.cones {n c a b : ℕ} (h : Good n c a b) (hac : a ≤ c) (hb : 1 ≤ b) :
    Good (n + (c - a)) c c b := by
  have := Good.steps hb (c - a) n a (by omega) h
  rwa [show a + (c - a) = c by omega] at this

/-- **Corollary B.** If `H` has cap at most `k` with `k ≤ c`, `ω(H) ≤ a` and `α(H) ≤ b` with
`1 ≤ a, b ≤ c` (`a, b ≥ 1` holds with `a = ω`, `b = α` as soon as `H` has a vertex), then
`G(c + 1) ≥ |H| + (c - a) + (c - b) + 1`. With `k₂ = c + 1`, `a = ω`, `b = α` this is
`G(k₂) ≥ |H| + (k₂ - 1 - ω) + (k₂ - 1 - α) + 1`. -/
theorem cor_B [Fintype V] {H : SimpleGraph V} {k c a b : ℕ} (hcap : CapLE H k) (hkc : k ≤ c)
    (ha : H.CliqueFree (a + 1)) (hb : H.IndepSetFree (b + 1))
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hac : a ≤ c) (hbc : b ≤ c) :
    ((Fintype.card V + (c - a) + (c - b) + 1 : ℕ) : ℕ∞) ≤ erdosG (c + 1) := by
  have hc : CapLE H c := fun S hS => (hcap S hS).trans hkc
  have h1 := (Good.of_type hc ha hb).cones hac hb1
  have h2 := h1.symm.cones hbc (by omega)
  obtain ⟨G, hG, -, -⟩ := h2
  exact_mod_cast le_erdosG_of_not (not_erdosProp_iff.mpr ⟨G, hG⟩)

end MathSpark
