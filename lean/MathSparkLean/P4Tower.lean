import MathSparkLean.Families

/-!
# The `P4` tower for every `t` (honest weak bound)

`P4` is not mixing-free, so no single multiplier gives its true growth (caps 2, 4, 10, 22,
52, 119 for `t = 1..6`, computed by exact profile composition, not proved here). What the
Int(c) relaxation does give, for every `K`, is `cap(P4[K]) ≤ 3 cap(K) - 1`
(LEXPOWER-reasoning.md, section 3: the LP maximum at `ρ = 3` is `-1`). Starting from the proved
`cap(P4^[2]) ≤ 4`, this yields `cap(P4^[t+2]) ≤ b t` with `b 0 = 4`, `b (t+1) = 3 b t - 1`,
so `G(b t + 1) ≥ 4^(t+2) + 1` for every `t`. The exponent is only `log 4 / log 3 ≈ 1.26`,
below the bull; matching the computed caps needs a profile invariant, not a cap.
-/

namespace MathSpark

open Finset

theorem P4_capLE_lex_three {W : Type} (K : SimpleGraph W) (c : ℕ) (hc : 2 ≤ c)
    (hK : CapLE K c) : CapLE (lex P4 K) (3 * c - 2) := by
  intro S hS
  obtain ⟨hcard, D, h⟩ := lex_numbers P4 K hK hS
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Fin.sum_univ_four, P4, SimpleGraph.fromRel_adj] at h0 h1 h2 h3
  simp (config := { decide := true }) only [ite_true, ite_false] at h0 h1 h2 h3
  rw [hcard, Fin.sum_univ_four]
  rcases h0 with h0 | ⟨h0, d0, h0d, h0e⟩ <;> rcases h1 with h1 | ⟨h1, d1, h1d, h1e⟩ <;>
    rcases h2 with h2 | ⟨h2, d2, h2d, h2e⟩ <;> rcases h3 with h3 | ⟨h3, d3, h3d, h3e⟩ <;> omega

/-- The cap bound for `P4^[t+2]`: `4, 10, 28, 82, ...`. -/
def p4Bound : ℕ → ℕ
  | 0 => 4
  | t + 1 => 3 * p4Bound t - 2

lemma p4Bound_ge (t : ℕ) : 2 ≤ p4Bound t := by
  induction t with
  | zero => decide
  | succ t ih => simp only [p4Bound]; omega

/-- `G(b_t + 1) ≥ 4^(t+2) + 1` for every `t`, with `b_t = p4Bound t`. -/
theorem erdosG_P4_tower (t : ℕ) : ((4 ^ (t + 2) + 1 : ℕ) : ℕ∞) ≤ erdosG (p4Bound t + 1) := by
  have : ∃ G : SimpleGraph (Fin (4 ^ (t + 2))), CapLE G (p4Bound t) := by
    induction t with
    | zero =>
      have h1 : CapLE (⊥ : SimpleGraph (Fin 1)) 1 := fun S _ => by simpa using S.card_le_univ
      have h2 := (P4_capLE_lex _ 1 (by norm_num) h1).comap
        (finProdFinEquiv.symm : Fin (4 * 1) ≃ Fin 4 × Fin 1)
      have h4 := (P4_capLE_lex _ 2 (by norm_num) h2).comap
        (finProdFinEquiv.symm : Fin (4 * (4 * 1)) ≃ Fin 4 × Fin (4 * 1))
      exact ⟨_, h4⟩
    | succ t ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨_, (P4_capLE_lex_three K _ (p4Bound_ge t) hK).comap
        ((finCongr (pow_succ' 4 (t + 2))).trans finProdFinEquiv.symm)⟩
  exact le_erdosG_of_not (not_erdosProp_iff.mpr this)

end MathSpark
