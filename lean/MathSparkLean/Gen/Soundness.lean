import Mathlib
import MathSparkLean.Gen.Checker

/-!
# Soundness of the generic checker

For a packed adjacency matrix `A` on `n` vertices satisfying `RowsOK n A` (symmetric, no
loops), `graph n A h` is the graph. `Safe n A s d inc avail` says no `S` with
`inc ⊆ S ⊆ avail` and `|S| = s` induces a `d`-regular subgraph. Safety follows from a failed
pruning test (`safe_of_not_ok`), from both branches on any vertex (`safe_split`), or from a
passing certificate run (`safe_of_cert`), whatever the certificate says.
-/

namespace MathSpark.Gen

open Finset

/-- The vertices of `Fin n` whose bit is set in `m`. -/
def bits (n m : ℕ) : Finset (Fin n) := univ.filter fun j => m.testBit j

@[simp] lemma mem_bits {n m : ℕ} {j : Fin n} : j ∈ bits n m ↔ m.testBit j = true := by
  simp [bits]

lemma bits_and (n a b : ℕ) : bits n (a &&& b) = bits n a ∩ bits n b := by
  ext j; simp [Nat.testBit_and]

/-! ## Kernel primitives as ordinary notation -/

lemma p_add (a b : ℕ) : Nat.add a b = a + b := rfl
lemma p_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma p_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma p_div (a b : ℕ) : Nat.div a b = a / b := rfl
lemma p_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma p_pow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
lemma p_land (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma p_lor (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma p_xor (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma p_shr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma p_ble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])
lemma p_beq (a b : ℕ) : Nat.beq a b = decide (a = b) := Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

/-! ## Bit counting -/

/-- Specification of bit counting: set bits among the lowest `k` bits. -/
def popc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => m % 2 + popc k (m / 2)

lemma popc_eq_card (n m : ℕ) :
    popc n m = (univ.filter fun j : Fin n => m.testBit j = true).card := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [popc, ih, card_filter, card_filter, Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    · simp [Fin.val_succ, Nat.testBit_succ]

lemma popc_add (a b m : ℕ) : popc (a + b) m = popc a m + popc b (m / 2 ^ a) := by
  induction a generalizing m with
  | zero => simp [popc]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, popc, popc, ih, Nat.div_div_eq_div_mul,
      pow_succ', add_assoc]

lemma popc_mod (a m : ℕ) : popc a (m % 2 ^ a) = popc a m := by
  induction a generalizing m with
  | zero => rfl
  | succ a ih =>
    rw [popc, popc, pow_succ', Nat.mod_mul_right_div_self, ih, Nat.mod_mul_right_mod]

lemma popc_zero (c : ℕ) : popc c 0 = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => simp [popc, ih]

lemma popc_of_lt {n a x : ℕ} (hx : x < 2 ^ n) (ha : n ≤ a) : popc a x = popc n x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [popc_add, Nat.div_eq_of_lt hx, popc_zero, add_zero]

lemma pc8_eq : ∀ b < 256, pc8 b = popc 8 b := by decide +kernel

lemma pcBytes_eq (b x : ℕ) : pcBytes b x = popc (8 * b) x := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    show Nat.add (pc8 (Nat.mod x 256)) (pcBytes b (Nat.shiftRight x 8)) = _
    simp only [p_add, p_mod, p_shr, Nat.shiftRight_eq_div_pow]
    rw [ih, pc8_eq _ (Nat.mod_lt _ (by norm_num)), show (256 : ℕ) = 2 ^ 8 from rfl, popc_mod,
      show 8 * (b + 1) = 8 + 8 * b by ring, popc_add]

lemma pcN_eq (n m : ℕ) : pcN n m = popc n m := by
  simp only [pcN, p_add, p_div, p_mod, p_pow]
  rw [pcBytes_eq, popc_of_lt (Nat.mod_lt _ (by positivity)) (by omega), popc_mod]

lemma card_bits (n m : ℕ) : (bits n m).card = pcN n m := by
  rw [pcN_eq, popc_eq_card]; rfl

/-! ## The graph of a packed matrix -/

/-- Symmetric with no loops, as the checker assumes. Decided per witness by the kernel. -/
def RowsOK (n A : ℕ) : Prop :=
  (∀ v w : Fin n, (row n A v).testBit w = (row n A w).testBit v) ∧
    ∀ v : Fin n, (row n A v).testBit v = false

/-- The graph with packed adjacency matrix `A`: `v ~ w` iff bit `w` of row `v` is set. -/
def graph (n A : ℕ) (h : RowsOK n A) : SimpleGraph (Fin n) where
  Adj v w := (row n A v).testBit w = true
  symm := ⟨fun v w hvw => by simpa [h.1 v w] using hvw⟩
  loopless := ⟨fun v hv => by simp [h.2 v] at hv⟩

lemma bits_comp {n A : ℕ} (v : Fin n) :
    bits n (comp n A v) = univ.filter fun j : Fin n => j ≠ v ∧ (row n A v).testBit j = false := by
  ext j
  have hj : (2 ^ n - 1).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using j.isLt
  by_cases hjv : j = v
  · subst hjv; simp [comp, Nat.testBit_xor, Nat.testBit_or, hj]
  · have : (v : ℕ) ≠ j := fun h => hjv (Fin.ext h.symm)
    cases hr : (row n A v).testBit j <;>
      simp [comp, Nat.testBit_xor, Nat.testBit_or, hj, hjv, this, hr]

/-- Inside `S`, a vertex `v ∈ S` has `|S| - 1` other vertices: neighbours plus the rest. -/
lemma card_comp_add {n A : ℕ} (h : RowsOK n A) (S : Finset (Fin n)) {v : Fin n} (hv : v ∈ S) :
    (S ∩ bits n (comp n A v)).card + (S ∩ bits n (row n A v)).card + 1 = S.card := by
  have e1 : S ∩ bits n (comp n A v) =
      (S.erase v).filter fun j : Fin n => ¬ (row n A v).testBit j = true := by
    ext j; rw [bits_comp]; simp only [mem_inter, mem_filter, mem_univ, true_and, mem_erase,
      Bool.not_eq_true]; tauto
  have e2 : S ∩ bits n (row n A v) = (S.erase v).filter fun j : Fin n => (row n A v).testBit j = true := by
    ext j
    by_cases hjv : j = v
    · subst hjv; simp [h.2 j]
    · simp [hjv]
  rw [e1, e2, add_comm ((S.erase v).filter _).card,
    card_filter_add_card_filter_not, card_erase_of_mem hv]
  have := card_pos.mpr ⟨v, hv⟩
  omega

/-! ## Safety -/

/-- No admissible `S` (with `inc ⊆ S ⊆ avail`, `|S| = s`) is `d`-regular. -/
def Safe (n A s d inc avail : ℕ) : Prop :=
  ∀ S : Finset (Fin n), bits n inc ⊆ S → S ⊆ bits n avail → S.card = s →
    (∀ v ∈ S, (S ∩ bits n (row n A v)).card = d) → False

lemma tb_eq (m v : ℕ) : tb m v = m.testBit v := by
  unfold tb
  rw [Nat.testBit]
  simp only [p_beq, p_land, p_shr, Nat.and_one_is_mod, Nat.and_comm 1]
  rcases Nat.mod_two_eq_zero_or_one (m >>> v) with h | h <;> simp [h]

/-- On an admissible regular `S`, every pruning test passes. -/
lemma okV_of {n A s d inc avail : ℕ} (h : RowsOK n A) (S : Finset (Fin n))
    (hinc : bits n inc ⊆ S) (havail : S ⊆ bits n avail) (hcard : S.card = s)
    (hreg : ∀ v ∈ S, (S ∩ bits n (row n A v)).card = d) (v : ℕ) :
    okV n A s d inc avail v = true := by
  unfold okV
  by_cases hv : n ≤ v
  · simp [p_ble, hv]
  cases hb : tb inc v
  · simp
  have hb' := hb
  rw [tb_eq] at hb'
  have hvS : (⟨v, by omega⟩ : Fin n) ∈ S := hinc (by simpa using hb')
  have hd := hreg _ hvS
  have hc := card_comp_add h S hvS
  simp only at hd hc
  simp only [p_ble, p_add, p_land, hv, decide_false, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq, ← card_bits, bits_and]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [← hd, inter_comm]; exact card_le_card (inter_subset_inter_right hinc)
  · rw [← hd, inter_comm (bits n (row n A v))]
    exact card_le_card (inter_subset_inter_right havail)
  · have := card_le_card (inter_subset_inter_left (s := bits n (comp n A v)) hinc)
    rw [inter_comm S] at hc
    omega
  · have := card_le_card (inter_subset_inter_left (s := bits n (comp n A v)) havail)
    rw [inter_comm S] at hc
    omega

lemma ok_of {n A s d inc avail : ℕ} (h : RowsOK n A) (S : Finset (Fin n))
    (hinc : bits n inc ⊆ S) (havail : S ⊆ bits n avail) (hcard : S.card = s)
    (hreg : ∀ v ∈ S, (S ∩ bits n (row n A v)).card = d) : ok n A s d inc avail = true := by
  have h1 : pcN n inc ≤ s := by rw [← card_bits, ← hcard]; exact card_le_card hinc
  have h2 : s ≤ pcN n avail := by rw [← card_bits, ← hcard]; exact card_le_card havail
  have hl : ∀ k rem, okLoop n A s d inc avail k rem = true := by
    intro k
    induction k with
    | zero => intro rem; rfl
    | succ k ih =>
      intro rem
      show (Nat.beq rem 0 || (okV n A s d inc avail (lowIdx rem) &&
        okLoop n A s d inc avail k (Nat.xor rem (Nat.pow 2 (lowIdx rem))))) = true
      rw [okV_of h S hinc havail hcard hreg, ih]; simp
  simp only [ok, p_ble, decide_eq_true h1, decide_eq_true h2, hl, Bool.and_self]

theorem safe_of_not_ok {n A s d inc avail : ℕ} (h : RowsOK n A)
    (hok : ok n A s d inc avail = false) : Safe n A s d inc avail := by
  intro S hinc havail hcard hreg
  rw [ok_of h S hinc havail hcard hreg] at hok
  cases hok

/-- Branching on any `u`: `u ∈ S` or `u ∉ S`. -/
theorem safe_split {n A s d inc avail : ℕ} (u : ℕ)
    (h1 : Safe n A s d (Nat.lor inc (Nat.pow 2 u)) avail)
    (h0 : Safe n A s d inc (Nat.xor avail (Nat.pow 2 u))) : Safe n A s d inc avail := by
  intro S hinc havail hcard hreg
  by_cases hu : ∃ j ∈ S, j.val = u
  · obtain ⟨j, hjS, hj⟩ := hu
    refine h1 S ?_ havail hcard hreg
    intro i hi
    simp only [mem_bits, p_lor, p_pow, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | hi
    · exact hinc (by simpa using hi)
    · rwa [show i = j from Fin.ext (by omega)]
  · push Not at hu
    refine h0 S hinc ?_ hcard hreg
    intro i hi
    have hA : avail.testBit i = true := by simpa using havail hi
    have hU : (2 ^ u).testBit i = false := by simp [Nat.testBit_two_pow, (hu i hi).symm]
    simp [p_xor, p_pow, Nat.testBit_xor, hA, hU]

/-- Same as `safe_split`, with the children's masks given as numerals (checked by `decide`). -/
theorem safe_split' {n A s d inc avail : ℕ} (u inc1 avail0 : ℕ)
    (e1 : Nat.lor inc (Nat.pow 2 u) = inc1) (e0 : Nat.xor avail (Nat.pow 2 u) = avail0)
    (h1 : Safe n A s d inc1 avail) (h0 : Safe n A s d inc avail0) : Safe n A s d inc avail :=
  safe_split u (e1 ▸ h1) (e0 ▸ h0)

/-- A passing certificate run proves safety, whatever the certificate contains. -/
theorem safe_of_cert {n A s d : ℕ} (h : RowsOK n A) (f : ℕ) :
    ∀ inc avail cert, certSearch n A s d f inc avail cert ≠ 0 → Safe n A s d inc avail := by
  induction f with
  | zero => intro inc avail cert hc; exact absurd rfl hc
  | succ f ih =>
    intro inc avail cert hc
    change node (certSearch n A s d f) n A s d inc avail cert ≠ 0 at hc
    unfold node at hc
    cases hok : ok n A s d inc avail
    · exact safe_of_not_ok h hok
    rw [hok] at hc
    simp only [cond_true] at hc
    cases hund : Nat.beq (Nat.xor avail (Nat.land avail inc)) 0
    · rw [hund] at hc
      simp only [cond_false] at hc
      set u := Nat.mod cert 64
      cases hr : certSearch n A s d f (Nat.lor inc (Nat.pow 2 u)) avail (Nat.div cert 64) with
      | zero => rw [hr] at hc; exact absurd rfl hc
      | succ c =>
        rw [hr] at hc
        exact safe_split u (ih _ _ _ (by rw [hr]; exact Nat.succ_ne_zero c)) (ih _ _ _ hc)
    · rw [hund] at hc; exact absurd rfl hc

/-- If every root `(s, d)` with `k ≤ s ≤ n`, `d < s` is safe, `graph n A h` has no induced
regular subgraph on at least `k ≥ 1` vertices (stated with `bits`; see `Main.lean`). -/
theorem noRegular_of_safe {n A k : ℕ} (h : RowsOK n A) (hk : 0 < k)
    (hall : ∀ s, k ≤ s → s ≤ n → ∀ d < s, Safe n A s d 0 (2 ^ n - 1))
    (S : Finset (Fin n)) (hS : k ≤ S.card) (d : ℕ)
    (hd : ∀ v ∈ S, (S ∩ bits n (row n A v)).card = d) : False := by
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.mp (by omega)
  have hdS : d < S.card := by
    have := card_comp_add h S hv; rw [hd v hv] at this; omega
  refine hall S.card hS (card_le_univ _ |>.trans (by simp)) d hdS S ?_ ?_ rfl hd
  · intro j hj; simp at hj
  · intro j _
    rw [mem_bits, Nat.testBit_two_pow_sub_one]; simpa using j.isLt

end MathSpark.Gen
