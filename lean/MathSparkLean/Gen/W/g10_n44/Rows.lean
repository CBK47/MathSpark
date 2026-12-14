import MathSparkLean.Gen.Soundness
import MathSparkLean.Gen.Witnesses

namespace MathSpark.Gen.W.g10_n44
open MathSpark.Gen

theorem rows : RowsOK 44 Witness.g10_n44 := by unfold RowsOK; decide +kernel

end MathSpark.Gen.W.g10_n44
