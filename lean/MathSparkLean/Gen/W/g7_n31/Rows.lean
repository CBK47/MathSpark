import MathSparkLean.Gen.Soundness
import MathSparkLean.Gen.Witnesses

namespace MathSpark.Gen.W.g7_n31
open MathSpark.Gen

theorem rows : RowsOK 31 Witness.g7_n31 := by unfold RowsOK; decide +kernel

end MathSpark.Gen.W.g7_n31
