import Mathlib

/-!
# The statement: G(k) for Erdős problem #82

`G k` is the least `m` such that every graph on `m` vertices has an induced regular subgraph
on at least `k` vertices. These definitions are the part of the project to read and trust.
-/

namespace MathSpark

open Finset

open Classical in
/-- `S` induces a regular subgraph of `G`: every vertex of `S` has the same number of
neighbours inside `S`. -/
def IsRegularInduced {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ d : ℕ, ∀ v ∈ S, (S.filter (G.Adj v)).card = d

/-- Every graph on `m` vertices has an induced regular subgraph on at least `k` vertices. -/
def ErdosProp (k m : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), k ≤ S.card ∧ IsRegularInduced G S

/-- `G(k)` from Erdős problem #82: the least `m` with `ErdosProp k m`, valued in `ℕ∞`
(it would be `⊤` if there were no such `m`, so no Ramsey theorem is needed here). -/
noncomputable def erdosG (k : ℕ) : ℕ∞ := ⨅ (m : ℕ) (_ : ErdosProp k m), (m : ℕ∞)

/-- `ErdosProp` is monotone in the number of vertices. -/
theorem ErdosProp.mono {k m m' : ℕ} (h : ErdosProp k m) (hm : m ≤ m') : ErdosProp k m' := by
  classical
  intro G'
  let e : Fin m ↪ Fin m' := Fin.castLEEmb hm
  obtain ⟨S, hk, d, hd⟩ := h (G'.comap e)
  refine ⟨S.map e, by simpa using hk, d, ?_⟩
  intro v' hv'
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hv'
  rw [← hd v hv, filter_map, card_map]
  congr 1

/-! ## Complements

Regularity of an induced subgraph is preserved by taking the complement graph (degree `d`
becomes `|S| - 1 - d`). This is why MathSpark keys its graph classes by the smaller of a
graph's canonical form and its complement's. -/

lemma card_filter_compl_adj {V : Type*} (G : SimpleGraph V) [DecidableEq V] (S : Finset V)
    {v : V} (hv : v ∈ S) [DecidablePred (G.Adj v)] [DecidablePred (Gᶜ.Adj v)] :
    (S.filter (Gᶜ.Adj v)).card + (S.filter (G.Adj v)).card + 1 = S.card := by
  have hsplit : S.filter (fun w => ¬ G.Adj v w) = insert v (S.filter (Gᶜ.Adj v)) := by
    ext w
    by_cases hw : w = v
    · subst hw; simp [hv]
    · simp [SimpleGraph.compl_adj, hw, Ne.symm hw]
  have hnot : v ∉ S.filter (Gᶜ.Adj v) := by simp
  have := card_filter_add_card_filter_not (s := S) (G.Adj v)
  rw [hsplit, card_insert_of_notMem hnot] at this
  omega

theorem IsRegularInduced.compl {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (h : IsRegularInduced G S) : IsRegularInduced Gᶜ S := by
  classical
  obtain ⟨d, hd⟩ := h
  refine ⟨S.card - 1 - d, fun v hv => ?_⟩
  have := card_filter_compl_adj G S hv
  have h2 := hd v hv
  convert (by omega : (S.filter (Gᶜ.Adj v)).card = S.card - 1 - d)

theorem isRegularInduced_compl_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} :
    IsRegularInduced Gᶜ S ↔ IsRegularInduced G S :=
  ⟨fun h => compl_compl G ▸ h.compl, IsRegularInduced.compl⟩

end MathSpark
