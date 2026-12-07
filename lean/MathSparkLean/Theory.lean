import MathSparkLean.Spec

/-!
# General facts about G(k)

* `ramsey`: a graph on at least `(s + t).choose s` vertices has a clique of size `s + 1` or
  an independent set of size `t + 1` (Erdős–Szekeres bound, proved here; Mathlib has no graph
  Ramsey theorem yet).
* Cliques and independent sets induce regular subgraphs, so `ErdosProp (k + 1) ((2k).choose k)`:
  `G(k)` is finite, with `G(k + 1) ≤ (2k).choose k`.
* `G` is monotone in `k`, and `G(k) ≥ k`.
-/

namespace MathSpark

open Finset

variable {V : Type*} [DecidableEq V]

/-- A clique or an independent set induces a regular subgraph. -/
lemma isRegularInduced_of_clique (G : SimpleGraph V) {C : Finset V}
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) : IsRegularInduced G C := by
  classical
  refine ⟨C.card - 1, fun v hv => ?_⟩
  rw [show C.filter (G.Adj v) = C.erase v by
    ext w; by_cases hw : w = v
    · subst hw; simp
    · simp only [mem_filter, mem_erase, ne_eq, hw, not_false_eq_true, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hC v hv w h (Ne.symm hw)⟩⟩]
  rw [card_erase_of_mem hv]

omit [DecidableEq V] in
lemma isRegularInduced_of_indep (G : SimpleGraph V) {C : Finset V}
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y) : IsRegularInduced G C := by
  classical
  refine ⟨0, fun v hv => ?_⟩
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w hw hvw
  exact hC v hv w hw (G.ne_of_adj hvw) hvw

/-- Ramsey's theorem for graphs, with the bound `R(s+1, t+1) ≤ (s + t).choose s`. -/
theorem ramsey (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ N s t, s + t = N → ∀ U : Finset V, (s + t).choose s ≤ U.card →
      ∃ C ⊆ U, (C.card = s + 1 ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∨
        (C.card = t + 1 ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y) := by
  intro N
  induction N with
  | zero =>
    intro s t hst U hU
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
    obtain ⟨v, hv⟩ : U.Nonempty := card_pos.mp (by simpa using hU)
    exact ⟨{v}, by simpa using hv, Or.inl ⟨by simp, by simp⟩⟩
  | succ N ih =>
    intro s t hst U hU
    -- a single vertex is a clique of size 1 and an independent set of size 1
    have single : U.Nonempty → ∃ C ⊆ U, C.card = 1 ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y) := by
      rintro ⟨v, hv⟩
      exact ⟨{v}, by simpa using hv, by simp, by simp, by simp⟩
    have hpos : 0 < U.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hU
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain ⟨C, hCU, h1, hc, -⟩ := single (card_pos.mp hpos)
      exact ⟨C, hCU, Or.inl ⟨h1, hc⟩⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · obtain ⟨C, hCU, h1, -, hi⟩ := single (card_pos.mp hpos)
      exact ⟨C, hCU, Or.inr ⟨h1, hi⟩⟩
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    set Nb := (U.erase v).filter (G.Adj v)
    set Mb := (U.erase v).filter (fun w => ¬ G.Adj v w)
    have hsplit : Nb.card + Mb.card = U.card - 1 := by
      rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
    have hpascal : (s + 1 + (t + 1)).choose (s + 1) =
        (s + (t + 1)).choose s + ((s + 1) + t).choose (s + 1) := by
      rw [show s + 1 + (t + 1) = (s + t + 1) + 1 by ring, Nat.choose_succ_succ,
        show s + t + 1 = s + (t + 1) by ring, show s + (t + 1) = (s + 1) + t by ring]
    by_cases hN : (s + (t + 1)).choose s ≤ Nb.card
    · obtain ⟨C, hCN, h⟩ := ih s (t + 1) (by omega) Nb hN
      have hCU : C ⊆ U := hCN.trans ((filter_subset _ _).trans (erase_subset _ _))
      have hvC : v ∉ C := fun h' => by have := hCN h'; simp [Nb] at this
      have hadj : ∀ w ∈ C, G.Adj v w := fun w hw => (mem_filter.mp (hCN hw)).2
      rcases h with ⟨h1, hc⟩ | ⟨h1, hi⟩
      · refine ⟨insert v C, insert_subset hv hCU, Or.inl ⟨by rw [card_insert_of_notMem hvC, h1], ?_⟩⟩
        intro x hx y hy hxy
        rw [mem_insert] at hx hy
        rcases hx with hxv | hx <;> rcases hy with hyv | hy
        · exact absurd (hxv.trans hyv.symm) hxy
        · rw [hxv]; exact hadj y hy
        · rw [hyv]; exact (hadj x hx).symm
        · exact hc x hx y hy hxy
      · exact ⟨C, hCU, Or.inr ⟨h1, hi⟩⟩
    · have hM : ((s + 1) + t).choose (s + 1) ≤ Mb.card := by omega
      obtain ⟨C, hCM, h⟩ := ih (s + 1) t (by omega) Mb hM
      have hCU : C ⊆ U := hCM.trans ((filter_subset _ _).trans (erase_subset _ _))
      have hvC : v ∉ C := fun h' => by have := hCM h'; simp [Mb] at this
      have hnadj : ∀ w ∈ C, ¬ G.Adj v w := fun w hw => (mem_filter.mp (hCM hw)).2
      rcases h with ⟨h1, hc⟩ | ⟨h1, hi⟩
      · exact ⟨C, hCU, Or.inl ⟨h1, hc⟩⟩
      · refine ⟨insert v C, insert_subset hv hCU, Or.inr ⟨by rw [card_insert_of_notMem hvC, h1], ?_⟩⟩
        intro x hx y hy hxy
        rw [mem_insert] at hx hy
        rcases hx with hxv | hx <;> rcases hy with hyv | hy
        · exact absurd (hxv.trans hyv.symm) hxy
        · rw [hxv]; exact hnadj y hy
        · rw [hyv]; exact fun h' => hnadj x hx h'.symm
        · exact hi x hx y hy hxy

/-- Every graph on `(2k).choose k` vertices has an induced regular subgraph on `k + 1`
vertices. -/
theorem erdosProp_choose (k : ℕ) : ErdosProp (k + 1) ((2 * k).choose k) := by
  classical
  intro G
  obtain ⟨C, -, h⟩ := ramsey G (k + k) k k rfl univ (by simp [two_mul])
  rcases h with ⟨h1, hc⟩ | ⟨h1, hi⟩
  · exact ⟨C, h1.ge, isRegularInduced_of_clique G hc⟩
  · exact ⟨C, h1.ge, isRegularInduced_of_indep G hi⟩

/-- `G(k + 1) ≤ (2k).choose k`; in particular `G(k)` is finite. -/
theorem erdosG_le_choose (k : ℕ) : erdosG (k + 1) ≤ ((2 * k).choose k : ℕ) :=
  iInf₂_le _ (erdosProp_choose k)

theorem erdosG_lt_top (k : ℕ) : erdosG k < ⊤ := by
  rcases k with _ | k
  · exact lt_of_le_of_lt (iInf₂_le 0 (fun G => ⟨∅, le_rfl, 0, by simp⟩)) (by simp)
  · exact lt_of_le_of_lt (erdosG_le_choose k) (WithTop.coe_lt_top _)

/-- Asking for fewer vertices is easier. -/
theorem ErdosProp.anti {k k' m : ℕ} (h : ErdosProp k m) (hk : k' ≤ k) : ErdosProp k' m :=
  fun G => (h G).imp fun _ ⟨hS, hr⟩ => ⟨hk.trans hS, hr⟩

theorem erdosG_mono {k k' : ℕ} (hk : k' ≤ k) : erdosG k' ≤ erdosG k :=
  le_iInf₂ fun m hm => iInf₂_le m (hm.anti hk)

/-- A graph on fewer than `k` vertices has no `k`-vertex subgraph at all, so `G(k) ≥ k`. -/
theorem erdosG_ge_self (k : ℕ) : (k : ℕ∞) ≤ erdosG k := by
  refine le_iInf₂ fun m hm => ?_
  by_contra hlt
  push Not at hlt
  have hmk : m < k := by exact_mod_cast hlt
  obtain ⟨S, hS, -⟩ := hm ⊥
  have := S.card_le_univ
  simp at this
  omega

end MathSpark
