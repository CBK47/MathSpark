import Mathlib
import MathSparkLean.Checker

/-!
# Soundness of the checker

`search_sound`: if `search f d inc avail = true` then no `S : Finset (Fin 31)` with
`bits inc ⊆ S ⊆ bits avail` and `|S| ≥ 7` has every vertex of degree `d` inside `S`
(in the witness graph `W`). The proof does not look at the branching heuristic `pick`.
-/

namespace MathSpark

open Finset

/-- The vertices of `Fin 31` whose bit is set in `m`. -/
def bits (m : ℕ) : Finset (Fin 31) := univ.filter fun j => m.testBit j

@[simp] lemma mem_bits {m : ℕ} {j : Fin 31} : j ∈ bits m ↔ m.testBit j = true := by
  simp [bits]

lemma bits_and (a b : ℕ) : bits (a &&& b) = bits a ∩ bits b := by
  ext j; simp [Nat.testBit_and]

/-! ## Bit counting -/

lemma popc_succ (k m : ℕ) : popc (k + 1) m = m % 2 + popc k (m / 2) := rfl

lemma popc_eq_card (n m : ℕ) :
    popc n m = (univ.filter fun j : Fin n => m.testBit j = true).card := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [popc_succ, ih, card_filter, card_filter, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    · simp [Fin.val_succ, Nat.testBit_succ]

lemma popc_add (a b m : ℕ) : popc (a + b) m = popc a m + popc b (m / 2 ^ a) := by
  induction a generalizing m with
  | zero => simp [popc]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, popc_succ, popc_succ, ih, Nat.div_div_eq_div_mul,
      pow_succ', add_assoc]

lemma popc_mod (a m : ℕ) : popc a (m % 2 ^ a) = popc a m := by
  induction a generalizing m with
  | zero => rfl
  | succ a ih =>
    rw [popc_succ, popc_succ, pow_succ', Nat.mod_mul_right_div_self, ih,
      Nat.mod_mul_right_mod]

lemma pc8_eq : ∀ b < 256, pc8 b = popc 8 b := by decide +kernel
lemma pc8_eq7 : ∀ b < 128, pc8 b = popc 7 b := by decide +kernel

lemma pc31_eq_popc (m : ℕ) : pc31 m = popc 31 m := by
  have h8 : ∀ x, pc8 (x % 256) = popc 8 x := fun x => by
    rw [pc8_eq _ (Nat.mod_lt _ (by norm_num))]; exact popc_mod 8 x
  have h7 : pc8 (m / 2 ^ 24 % 128) = popc 7 (m / 2 ^ 24) := by
    rw [pc8_eq7 _ (Nat.mod_lt _ (by norm_num))]; exact popc_mod 7 _
  simp only [pc31, Nat.shiftRight_eq_div_pow, h8, h7]
  rw [show (31 : ℕ) = 8 + (8 + (8 + 7)) from rfl, popc_add, popc_add, popc_add]
  simp only [Nat.div_div_eq_div_mul, ← pow_add, add_assoc]; norm_num

lemma card_bits (m : ℕ) : (bits m).card = pc31 m := by
  rw [pc31_eq_popc, popc_eq_card]; rfl

/-! ## The witness graph -/

lemma row_symm : ∀ v w : Fin 31, (row v).testBit w = (row w).testBit v := by decide +kernel
lemma row_irrefl : ∀ v : Fin 31, (row v).testBit v = false := by decide +kernel

/-- The 31-vertex witness graph: `v ~ w` iff bit `w` of row `v` is set. -/
def W : SimpleGraph (Fin 31) where
  Adj v w := (row v).testBit w = true
  symm := ⟨fun v w h => by simpa [row_symm v w] using h⟩
  loopless := ⟨fun v h => by simp [row_irrefl v] at h⟩

/-! ## The search -/

lemma okLoop_of (d inc avail : ℕ) (h : ∀ v < 31, okV d inc avail v = true) :
    ∀ k ≤ 31, okLoop d inc avail k = true := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    show (okV d inc avail (31 - (k + 1)) && okLoop d inc avail k) = true
    rw [h _ (by omega), ih (by omega), Bool.and_self]

theorem search_sound (d : ℕ) (f inc avail : ℕ) (h : search f d inc avail = true)
    (S : Finset (Fin 31)) (hinc : bits inc ⊆ S) (havail : S ⊆ bits avail) (hcard : 7 ≤ S.card)
    (hreg : ∀ v ∈ S, (S ∩ bits (row v)).card = d) : False := by
  induction f generalizing inc avail with
  | zero => change false = true at h; cases h
  | succ f ih =>
    change node (search f d) d inc avail = true at h
    -- the pruning test passes on any admissible regular `S`
    have hok : ok d inc avail = true := by
      have h7 : 7 ≤ pc31 avail := by rw [← card_bits]; exact hcard.trans (card_le_card havail)
      have hv : ∀ v < 31, okV d inc avail v = true := by
        intro v hv
        unfold okV
        cases hb : inc.testBit v
        · rfl
        · have hvS : (⟨v, hv⟩ : Fin 31) ∈ S := hinc (by simpa using hb)
          have hd := hreg _ hvS
          simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
          rw [← card_bits, ← card_bits, bits_and, bits_and]
          constructor
          · rw [← hd, inter_comm]; exact card_le_card (inter_subset_inter_right hinc)
          · rw [← hd, inter_comm (bits (row v))]
            exact card_le_card (inter_subset_inter_right havail)
      simp only [ok, decide_eq_true h7, okLoop_of d inc avail hv 31 le_rfl, Bool.and_self]
    simp only [node, hok, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨-, h1, h2⟩ := h
    set u := pick d inc (avail ^^^ (avail &&& inc))
    by_cases hu : ∃ j ∈ S, j.val = u
    · -- branch: `u ∈ S`
      obtain ⟨j, hjS, hj⟩ := hu
      refine ih _ _ h1 ?_ havail
      intro i hi
      simp only [mem_bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at hi
      rcases hi with hi | hi
      · exact hinc (by simpa using hi)
      · rwa [show i = j from Fin.ext (by omega)]
    · -- branch: `u ∉ S`
      push Not at hu
      refine ih _ _ h2 hinc ?_
      intro i hi
      have hA : avail.testBit i = true := by simpa using havail hi
      have hU : (2 ^ u).testBit i = false := by
        simp [(hu i hi).symm]
      simp [Nat.testBit_xor, hA, hU]

end MathSpark
