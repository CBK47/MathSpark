import MathSparkLean.Spec
import MathSparkLean.Gen.Soundness

/-! From safe roots to bounds on G(k): the bridge between the bitmask world and `Spec.lean`. -/

namespace MathSpark.Gen

open Finset

theorem noRegularInduced_of_safe {n A k : ℕ} (h : RowsOK n A) (hk : 0 < k)
    (hall : ∀ s, k ≤ s → s ≤ n → ∀ d < s, Safe n A s d 0 (2 ^ n - 1))
    (S : Finset (Fin n)) (hS : k ≤ S.card) : ¬ IsRegularInduced (graph n A h) S := by
  classical
  rintro ⟨d, hd⟩
  refine noRegular_of_safe h hk hall S hS d fun w hw => ?_
  rw [← hd w hw]
  congr 1; ext x; rw [mem_inter, mem_filter, mem_bits]; rfl

theorem not_erdosProp_of_safe {n A k : ℕ} (h : RowsOK n A) (hk : 0 < k)
    (hall : ∀ s, k ≤ s → s ≤ n → ∀ d < s, Safe n A s d 0 (2 ^ n - 1)) : ¬ ErdosProp k n :=
  fun hP => by
    obtain ⟨S, hS, hreg⟩ := hP (graph n A h)
    exact noRegularInduced_of_safe h hk hall S hS hreg

/-- A witness on `n` vertices gives `G(k) ≥ n + 1`. -/
theorem erdosProp_le_of_safe {n A k : ℕ} (h : RowsOK n A) (hk : 0 < k)
    (hall : ∀ s, k ≤ s → s ≤ n → ∀ d < s, Safe n A s d 0 (2 ^ n - 1))
    (m : ℕ) (hm : ErdosProp k m) : n + 1 ≤ m := by
  by_contra hlt
  exact not_erdosProp_of_safe h hk hall (hm.mono (by omega))

end MathSpark.Gen
