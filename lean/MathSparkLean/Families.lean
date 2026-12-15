import MathSparkLean.Compose

/-!
# Infinite families from mixing-free multipliers

* `bull_capLE_lex`: for every graph `K` with cap at most `c`, the lexicographic product
  `B[K]` of the bull with `K` has cap at most `3c` (LEXPOWER-reasoning.md, section 4.1).
* `erdosG_bull_pow`: `G(3^t + 1) ≥ 5^t + 1` for every `t`.
* `erdosG_bull_step`: `G(k + 1) ≥ m + 1` implies `G(3k + 1) ≥ 5m + 1`, i.e.
  `G(3k - 2) ≥ 5 G(k) - 4`.
* `erdosG_five_ge`: `G(5) ≥ 17` from `P4[P4]`.

The arithmetic in each case is the Lemma B shadow `lex_numbers`, split on which fibres are empty
and closed by `omega`. Credits: the bull argument is from the MathSpark note
LEXPOWER-reasoning.md; `P4[P4]` is named as extremal by Dyson and McKay (arXiv:2604.08215v3).
-/

namespace MathSpark

open Finset

/-- The bull: triangle `0, 1, 2`, pendant `3` on `0`, pendant `4` on `1`. -/
def bull : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4)] : List _)

theorem bull_capLE_lex {W : Type} (K : SimpleGraph W) (c : ℕ) (hK : CapLE K c) :
    CapLE (lex bull K) (3 * c) := by
  intro S hS
  obtain ⟨hcard, D, h⟩ := lex_numbers bull K hK hS
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [Fin.sum_univ_five, bull, SimpleGraph.fromRel_adj] at h0 h1 h2 h3 h4
  simp (config := { decide := true }) only [ite_true, ite_false] at h0 h1 h2 h3 h4
  rw [hcard, Fin.sum_univ_five]
  rcases h0 with h0 | ⟨h0, d0, h0d, h0e⟩ <;> rcases h1 with h1 | ⟨h1, d1, h1d, h1e⟩ <;>
    rcases h2 with h2 | ⟨h2, d2, h2d, h2e⟩ <;> rcases h3 with h3 | ⟨h3, d3, h3d, h3e⟩ <;>
    rcases h4 with h4 | ⟨h4, d4, h4d, h4e⟩ <;> omega

/-- `G(3^t + 1) ≥ 5^t + 1` for every `t`, from the powers of the bull. -/
theorem erdosG_bull_pow (t : ℕ) : ((5 ^ t + 1 : ℕ) : ℕ∞) ≤ erdosG (3 ^ t + 1) :=
  erdosG_pow_of_multiplier bull (fun K c hK => bull_capLE_lex K c hK) t

/-- `G(k + 1) ≥ m + 1` implies `G(3k + 1) ≥ 5m + 1`; that is, `G(3k - 2) ≥ 5 G(k) - 4`. -/
theorem erdosG_bull_step {k m : ℕ} (h : ((m + 1 : ℕ) : ℕ∞) ≤ erdosG (k + 1)) :
    ((5 * m + 1 : ℕ) : ℕ∞) ≤ erdosG (3 * k + 1) :=
  erdosG_step_of_multiplier bull (fun K c hK => bull_capLE_lex K c hK) h

/-! ## `P4[P4]` and `G(5) ≥ 17` -/

/-- The path `0 - 1 - 2 - 3`. -/
def P4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ ([(0, 1), (1, 2), (2, 3)] : List _)

/-- `P4[K]` with `K` of cap at most `c ≤ 2` has cap at most `2c`. (False for larger `c`:
`P4` is not mixing-free, and `P4^[3]` has cap 10.) -/
theorem P4_capLE_lex {W : Type} (K : SimpleGraph W) (c : ℕ) (hc : c ≤ 2) (hK : CapLE K c) :
    CapLE (lex P4 K) (2 * c) := by
  intro S hS
  obtain ⟨hcard, D, h⟩ := lex_numbers P4 K hK hS
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Fin.sum_univ_four, P4, SimpleGraph.fromRel_adj] at h0 h1 h2 h3
  simp (config := { decide := true }) only [ite_true, ite_false] at h0 h1 h2 h3
  rw [hcard, Fin.sum_univ_four]
  rcases h0 with h0 | ⟨h0, d0, h0d, h0e⟩ <;> rcases h1 with h1 | ⟨h1, d1, h1d, h1e⟩ <;>
    rcases h2 with h2 | ⟨h2, d2, h2d, h2e⟩ <;> rcases h3 with h3 | ⟨h3, d3, h3d, h3e⟩ <;> omega

/-- `G(5) ≥ 17`, witnessed by `P4[P4]` (sharp: `G(5) = 17`, Dyson and McKay). -/
theorem erdosG_five_ge : (17 : ℕ∞) ≤ erdosG 5 := by
  have h1 : CapLE (⊥ : SimpleGraph (Fin 1)) 1 := fun S _ => by simpa using S.card_le_univ
  have h2 := (P4_capLE_lex _ 1 (by norm_num) h1).comap
    (finProdFinEquiv.symm : Fin (4 * 1) ≃ Fin 4 × Fin 1)
  have h4 := (P4_capLE_lex _ 2 (by norm_num) h2).comap
    (finProdFinEquiv.symm : Fin (4 * (4 * 1)) ≃ Fin 4 × Fin (4 * 1))
  convert le_erdosG_of_not (not_erdosProp_iff.mpr ⟨_, h4⟩) using 1
  norm_num

end MathSpark
