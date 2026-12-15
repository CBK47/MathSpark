import MathSparkLean.Families
import MathSparkLean.FamiliesH8

/-! Mixed towers: `G(3^a 4^b + 1) ≥ 5^a 8^b + 1` for all `a, b` (bull and H8 multipliers in
any combination). -/

namespace MathSpark

theorem erdosG_mixed (a b : ℕ) :
    ((5 ^ a * 8 ^ b + 1 : ℕ) : ℕ∞) ≤ erdosG (3 ^ a * 4 ^ b + 1) := by
  have hb : ¬ ErdosProp (4 ^ b + 1) (8 ^ b) := by
    induction b with
    | zero => simpa using not_erdosProp_two_one
    | succ b ih =>
      rw [pow_succ', pow_succ']
      exact not_erdosProp_lex H8 (fun K c hK => H8_capLE_lex K c hK) ih
  have : ¬ ErdosProp (3 ^ a * 4 ^ b + 1) (5 ^ a * 8 ^ b) := by
    induction a with
    | zero => simpa using hb
    | succ a ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact not_erdosProp_lex bull (fun K c hK => bull_capLE_lex K c hK) ih
  simpa using le_erdosG_of_not this

end MathSpark
