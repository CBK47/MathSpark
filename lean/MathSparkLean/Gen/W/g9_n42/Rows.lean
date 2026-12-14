import MathSparkLean.Gen.Soundness
import MathSparkLean.Gen.Witnesses

namespace MathSpark.Gen.W.g9_n42
open MathSpark.Gen

theorem rows : RowsOK 42 Witness.g9_n42 := by unfold RowsOK; decide +kernel

end MathSpark.Gen.W.g9_n42
