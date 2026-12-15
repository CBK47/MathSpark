import MathSparkLean.Substitution
import MathSparkLean.Families

/-!
# `cap(P4^[4]) ≤ 22`: a bound-only profile certificate

The profile form of Lemma B (`profLE_subst`) is applied level by level up the `P4` tower, with
explicit profile supersets `Q t` described by a few linear conditions (found by exact
composition in Python, then checked here by `omega`):

* `Q0 = {(1, 0)}`, `Q1 = Int(2)`, `Q2 = Int(4)` without `(3, 1)`,
* `Q3 = {(s, d) : d < s ≤ 10, s ≠ 9, and d ∈ {3, 6} when s = 10}`,

so `cap(P4^[4]) ≤ 22`, which is the computed value, and `G(23) ≥ 257`. The cap-only bound of
`P4Tower.lean` gives 28 here: the gain comes from carrying profiles, not caps.
-/

namespace MathSpark

open Finset

/-- A profile superset of `K` is one for every fibre of `G[K]`. -/
lemma profLE_lex_fibre {ι W : Type*} (G : SimpleGraph ι) (K : SimpleGraph W) {P : Set (ℕ × ℕ)}
    (h : ProfLE K Set.univ P) (i : ι) : ProfLE (lex G K) (Set.univ ∩ {v | v.1 = i}) P := by
  classical
  intro S hS hne d hd
  have hfst : ∀ p ∈ S, p.1 = i := fun p hp => (hS p hp).2
  have hfib : fib S i = S.image Prod.snd := by
    ext w; simp only [mem_fib, mem_image]
    constructor
    · intro hw; exact ⟨(i, w), hw, rfl⟩
    · rintro ⟨p, hp, rfl⟩; rwa [← hfst p hp]
  have hcard : (S.image Prod.snd).card = S.card := by
    apply card_image_of_injOn
    intro p hp q hq hpq
    exact Prod.ext ((hfst p hp).trans (hfst q hq).symm) hpq
  rw [← hcard]
  refine h _ (fun _ _ => trivial) (hne.image _) d fun w hw => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  have := hd p hp
  rw [card_filter_lex_adj, hfst p hp, hfib] at this
  have h0 : (S.filter (fun q => G.Adj i q.1)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq hadj
    rw [hfst q hq] at hadj
    exact G.loopless.irrefl _ hadj
  rw [h0, add_zero] at this
  convert this

/-- One level of the `P4` tower in profile form, with the template sums written out. -/
theorem profLE_P4_lex {W : Type*} (K : SimpleGraph W) {P Q : Set (ℕ × ℕ)}
    (h : ProfLE K Set.univ P)
    (hQ : ∀ s0 s1 s2 s3 D : ℕ, s0 + s1 + s2 + s3 ≠ 0 →
      (s0 = 0 ∨ (s1 ≤ D ∧ (s0, D - s1) ∈ P)) →
      (s1 = 0 ∨ (s0 + s2 ≤ D ∧ (s1, D - (s0 + s2)) ∈ P)) →
      (s2 = 0 ∨ (s1 + s3 ≤ D ∧ (s2, D - (s1 + s3)) ∈ P)) →
      (s3 = 0 ∨ (s2 ≤ D ∧ (s3, D - s2) ∈ P)) →
      (s0 + s1 + s2 + s3, D) ∈ Q) :
    ProfLE (lex P4 K) Set.univ Q := by
  refine profLE_subst (isModularOn_lex P4 K) (fun i => profLE_lex_fibre P4 K h i) ?_
  intro s D hne hs
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2; have h3 := hs 3
  simp only [nbrWeight, Fin.sum_univ_four, P4, SimpleGraph.fromRel_adj] at h0 h1 h2 h3
  simp (config := { decide := true }) only [ite_true, ite_false, zero_add, add_zero]
    at h0 h1 h2 h3
  rw [Fin.sum_univ_four]
  refine hQ _ _ _ _ D ?_ h0 h1 h2 h3
  obtain ⟨i, hi⟩ := hne
  fin_cases i <;> simp_all

def Q0 : Set (ℕ × ℕ) := {p | p.1 = 1 ∧ p.2 = 0}
def Q1 : Set (ℕ × ℕ) := {p | p.2 < p.1 ∧ p.1 ≤ 2}
def Q2 : Set (ℕ × ℕ) := {p | p.2 < p.1 ∧ p.1 ≤ 4 ∧ ¬ (p.1 = 3 ∧ p.2 = 1)}
def Q3 : Set (ℕ × ℕ) :=
  {p | p.2 < p.1 ∧ p.1 ≤ 10 ∧ p.1 ≠ 9 ∧ (p.1 ≠ 10 ∨ p.2 = 3 ∨ p.2 = 6)}
def Q4 : Set (ℕ × ℕ) := {p | p.1 ≤ 22}

/-- Vertex types of the tower. -/
def p4Ty : ℕ → Type
  | 0 => Fin 1
  | t + 1 => Fin 4 × p4Ty t

/-- The tower, as graphs on iterated products. -/
def p4Pow : (t : ℕ) → SimpleGraph (p4Ty t)
  | 0 => (⊥ : SimpleGraph (Fin 1))
  | t + 1 => lex P4 (p4Pow t)

lemma profLE_p4Pow_zero : ProfLE (p4Pow 0) Set.univ Q0 := by
  classical
  intro S _ ⟨v, hv⟩ d hd
  have hS : S = {v} := by
    ext w; simp only [mem_singleton]
    exact ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _, fun h => h ▸ hv⟩
  subst hS
  have := hd v (mem_singleton_self v)
  have h0 : (({v} : Finset (p4Ty 0)).filter ((p4Pow 0).Adj v)).card = 0 := by
    rw [card_eq_zero]
    exact filter_eq_empty_iff.mpr fun _ _ h => (show False from h)
  simp only [Q0, Set.mem_ofPred_eq]
  exact ⟨card_singleton v, by omega⟩

set_option maxHeartbeats 1000000 in
theorem profLE_p4Pow_four : ProfLE (p4Pow 4) Set.univ Q4 := by
  have h1 : ProfLE (p4Pow 1) Set.univ Q1 := profLE_P4_lex _ profLE_p4Pow_zero (by
    intro s0 s1 s2 s3 D; simp only [Q0, Q1, Set.mem_ofPred_eq]; omega)
  have h2 : ProfLE (p4Pow 2) Set.univ Q2 := profLE_P4_lex _ h1 (by
    intro s0 s1 s2 s3 D; simp only [Q1, Q2, Set.mem_ofPred_eq]; omega)
  have h3 : ProfLE (p4Pow 3) Set.univ Q3 := profLE_P4_lex _ h2 (by
    intro s0 s1 s2 s3 D; simp only [Q2, Q3, Set.mem_ofPred_eq]; omega)
  exact profLE_P4_lex _ h3 (by
    intro s0 s1 s2 s3 D; simp only [Q3, Q4, Set.mem_ofPred_eq]; omega)

/-- `cap(P4^[4]) ≤ 22`. -/
theorem capLE_p4Pow_four : CapLE (p4Pow 4) 22 :=
  profLE_p4Pow_four.capLE fun _ hp => hp

/-- `G(23) ≥ 257`, from `P4^[4]` (256 vertices, cap at most 22). -/
theorem erdosG_twentythree_ge_P4 : (257 : ℕ∞) ≤ erdosG 23 := by
  have e : Fin 256 ≃ p4Ty 4 :=
    (show Fin 256 ≃ Fin 4 × (Fin 4 × (Fin 4 × (Fin 4 × Fin 1))) from
      (Fintype.equivFinOfCardEq (by simp)).symm)
  have := le_erdosG_of_not (not_erdosProp_iff.mpr ⟨_, capLE_p4Pow_four.comap e⟩)
  exact_mod_cast this

end MathSpark
