import MathSparkLean.Compose

/-!
# The 8-vertex multiplier `H8 = GjsGa{`

`H8` (graph6 `GjsGa{`, from LEXPOWER-reasoning.md, section 4.2) satisfies
`cap(H8[K]) ≤ 4 cap(K)` for every `K`. The proof splits on which of the 8 fibres are empty
(256 cases) and closes each with `omega`, which replaces the floating-point LP of the note.
Consequence: `G(4^t + 1) ≥ 8^t + 1` for all `t`, and `G(4k - 3) ≥ 8 G(k) - 7`.
-/

namespace MathSpark

open Finset

/-- `H8 = GjsGa{`, with the edge list of LEXPOWER-reasoning.md, section 4.2. -/
def H8 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ ([(0, 1), (0, 4), (1, 2), (1, 3), (1, 4), (1, 7),
    (2, 3), (3, 4), (3, 6), (3, 7), (4, 5), (4, 7), (5, 7), (6, 7)] : List _)

set_option maxHeartbeats 0 in
theorem H8_capLE_lex {W : Type} (K : SimpleGraph W) (c : ℕ) (hK : CapLE K c) :
    CapLE (lex H8 K) (4 * c) := by
  intro S hS
  obtain ⟨hcard, D, h⟩ := lex_numbers H8 K hK hS
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  clear h
  simp only [Fin.sum_univ_eight, H8, SimpleGraph.fromRel_adj] at h0 h1 h2 h3 h4 h5 h6 h7
  simp (config := { decide := true }) only [ite_true, ite_false] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [hcard, Fin.sum_univ_eight]
  clear hcard hS
  rcases h0 with h0 | ⟨h0, d0, h0d, h0e⟩ <;> rcases h1 with h1 | ⟨h1, d1, h1d, h1e⟩ <;>
    rcases h2 with h2 | ⟨h2, d2, h2d, h2e⟩ <;> rcases h3 with h3 | ⟨h3, d3, h3d, h3e⟩ <;>
    rcases h4 with h4 | ⟨h4, d4, h4d, h4e⟩ <;> rcases h5 with h5 | ⟨h5, d5, h5d, h5e⟩ <;>
    rcases h6 with h6 | ⟨h6, d6, h6d, h6e⟩ <;> rcases h7 with h7 | ⟨h7, d7, h7d, h7e⟩ <;> omega

/-- `G(4^t + 1) ≥ 8^t + 1` for every `t`, from the powers of `H8`. -/
theorem erdosG_H8_pow (t : ℕ) : ((8 ^ t + 1 : ℕ) : ℕ∞) ≤ erdosG (4 ^ t + 1) :=
  erdosG_pow_of_multiplier H8 (fun K c hK => H8_capLE_lex K c hK) t

/-- `G(k + 1) ≥ m + 1` implies `G(4k + 1) ≥ 8m + 1`; that is, `G(4k - 3) ≥ 8 G(k) - 7`. -/
theorem erdosG_H8_step {k m : ℕ} (h : ((m + 1 : ℕ) : ℕ∞) ≤ erdosG (k + 1)) :
    ((8 * m + 1 : ℕ) : ℕ∞) ≤ erdosG (4 * k + 1) :=
  erdosG_step_of_multiplier H8 (fun K c hK => H8_capLE_lex K c hK) h

end MathSpark
