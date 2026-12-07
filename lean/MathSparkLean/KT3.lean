import MathSparkLean.Gen.Checker
import MathSparkLean.Gen.Witnesses
open MathSpark.Gen
def node2 (rec : Nat → Nat → Bool) (n A s d inc avail : Nat) : Bool :=
  !ok n A s d inc avail ||
    (let und := Nat.xor avail (Nat.land avail inc)
     !Nat.beq und 0 &&
       (let u := lowIdx und
        force (Nat.lor inc (Nat.pow 2 u)) (fun i => rec i avail) &&
          force (Nat.xor avail (Nat.pow 2 u)) (fun a => rec inc a)))
def search2 (n A s d fuel inc avail : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih inc avail => node2 ih n A s d inc avail) fuel inc avail
def cnt2 (n A s d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f + 1, inc, avail =>
    if !ok n A s d inc avail then 1 else
      let und := avail ^^^ (avail &&& inc)
      if und == 0 then 1 else
        let u := lowIdx und
        1 + cnt2 n A s d f (inc ||| 2 ^ u) avail + cnt2 n A s d f inc (avail ^^^ 2 ^ u)
#eval cnt2 31 Witness.g7_n31 14 6 32 0 (2^31-1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem t : search2 31 Witness.g7_n31 14 6 32 0 (2^31-1) = true := by decide +kernel
