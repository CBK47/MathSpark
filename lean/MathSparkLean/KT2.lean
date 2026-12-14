import MathSparkLean.Gen.Checker
import MathSparkLean.Gen.Witnesses
open MathSpark.Gen
def cnt (n A s d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f + 1, inc, avail =>
    if !ok n A s d inc avail then 1 else
      let und := avail ^^^ (avail &&& inc)
      if und == 0 then 1 else
        let u := pick n A s d inc und
        1 + cnt n A s d f (inc ||| 2 ^ u) avail + cnt n A s d f inc (avail ^^^ 2 ^ u)
#eval cnt 31 Witness.g7_n31 10 3 32 0 (2^31-1)
#eval cnt 31 Witness.g7_n31 12 4 32 0 (2^31-1)
