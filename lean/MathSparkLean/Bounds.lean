import MathSparkLean.Theory
import MathSparkLean.Gen.W.g7_n31.Tree
import MathSparkLean.Gen.W.g8_n36.Tree
import MathSparkLean.Gen.W.g9_n42.Tree
import MathSparkLean.Gen.W.g10_n44.Tree

/-!
# Lower bounds from the generic checker

Each `Gen.W.<name>.bound` is checked by the kernel from one witness graph (see
`MathSparkLean/Gen/Witnesses.lean`). Together with `Theory.lean` this gives, for example,
`37 ≤ G(8) ≤ 3432`.
-/

namespace MathSpark

theorem erdosG_seven_ge' : (32 : ℕ∞) ≤ erdosG 7 :=
  le_iInf₂ fun m hm => by exact_mod_cast Gen.W.g7_n31.bound m hm

theorem erdosG_eight_ge : (37 : ℕ∞) ≤ erdosG 8 :=
  le_iInf₂ fun m hm => by exact_mod_cast Gen.W.g8_n36.bound m hm

theorem erdosG_nine_ge : (43 : ℕ∞) ≤ erdosG 9 :=
  le_iInf₂ fun m hm => by exact_mod_cast Gen.W.g9_n42.bound m hm

theorem erdosG_ten_ge : (45 : ℕ∞) ≤ erdosG 10 :=
  le_iInf₂ fun m hm => by exact_mod_cast Gen.W.g10_n44.bound m hm

end MathSpark
