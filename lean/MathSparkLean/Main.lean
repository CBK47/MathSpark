import MathSparkLean.Spec
import MathSparkLean.Soundness
import MathSparkLean.AllDegrees

/-!
# G(7) ≥ 32 (Erdős problem #82)

`G k` is the least `m` such that every graph on `m` vertices has an induced regular subgraph
on at least `k` vertices. A 31-vertex graph with no induced regular subgraph on 7 or more
vertices shows `G 7 ≥ 32`.

The statements in this file (`IsRegularInduced`, `ErdosProp`, `erdosG` and the theorems) are
the part to read; everything about bitmasks lives in `Checker.lean` and `Soundness.lean`.
-/

namespace MathSpark

open Finset

/-- The witness graph `W` (see `witness.g6`) has no induced regular subgraph on 7 or more
vertices. -/
theorem witness_noRegular (S : Finset (Fin 31)) (hS : 7 ≤ S.card) :
    ¬ IsRegularInduced W S := by
  classical
  rintro ⟨d, hd⟩
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.mp (by omega)
  have hd32 : d < 32 := by
    rw [← hd v hv]
    exact Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
  refine search_sound d 32 0 (2 ^ 31 - 1) (checkDeg_all d hd32) S ?_ ?_ hS ?_
  · intro j hj; simp at hj
  · intro j _
    exact mem_bits.mpr ((by decide : ∀ j : Fin 31, (2 ^ 31 - 1).testBit j = true) j)
  · intro w hw
    rw [← hd w hw]
    congr 1; ext x; rw [mem_inter, mem_filter, mem_bits]; rfl

theorem not_erdosProp_7_31 : ¬ ErdosProp 7 31 := fun h => by
  obtain ⟨S, hS, hreg⟩ := h W
  exact witness_noRegular S hS hreg

/-- Main theorem: if every graph on `m` vertices has an induced regular subgraph on at least 7
vertices, then `m ≥ 32`. -/
theorem erdosProp_seven_le {m : ℕ} (h : ErdosProp 7 m) : 32 ≤ m := by
  by_contra hm
  exact not_erdosProp_7_31 (h.mono (by omega))

/-- `G(7) ≥ 32`. -/
theorem erdosG_seven_ge : (32 : ℕ∞) ≤ erdosG 7 :=
  le_iInf₂ fun m hm => by exact_mod_cast erdosProp_seven_le hm

/-- The complement of the witness is also a witness. -/
theorem witness_compl_noRegular (S : Finset (Fin 31)) (hS : 7 ≤ S.card) :
    ¬ IsRegularInduced Wᶜ S :=
  fun h => witness_noRegular S hS (isRegularInduced_compl_iff.mp h)

end MathSpark
