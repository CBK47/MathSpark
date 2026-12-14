import MathSparkLean.Gen.Soundness
import MathSparkLean.Gen.Witnesses

namespace MathSpark.Gen.W.g8_n36
open MathSpark.Gen

theorem rows : RowsOK 36 Witness.g8_n36 := by unfold RowsOK; decide +kernel

end MathSpark.Gen.W.g8_n36
