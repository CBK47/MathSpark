import MathSparkLean.Deg.D00
import MathSparkLean.Deg.D01
import MathSparkLean.Deg.D02
import MathSparkLean.Deg.D03
import MathSparkLean.Deg.D04
import MathSparkLean.Deg.D05
import MathSparkLean.Deg.D06
import MathSparkLean.Deg.D07
import MathSparkLean.Deg.D08
import MathSparkLean.Deg.D09
import MathSparkLean.Deg.D10
import MathSparkLean.Deg.D11
import MathSparkLean.Deg.D12
import MathSparkLean.Deg.D13
import MathSparkLean.Deg.D14
import MathSparkLean.Deg.D15
import MathSparkLean.Deg.D16
import MathSparkLean.Deg.D17
import MathSparkLean.Deg.D18
import MathSparkLean.Deg.D19
import MathSparkLean.Deg.D20
import MathSparkLean.Deg.D21
import MathSparkLean.Deg.D22
import MathSparkLean.Deg.D23
import MathSparkLean.Deg.D24
import MathSparkLean.Deg.D25
import MathSparkLean.Deg.D26
import MathSparkLean.Deg.D27
import MathSparkLean.Deg.D28
import MathSparkLean.Deg.D29
import MathSparkLean.Deg.D30
import MathSparkLean.Deg.D31

/-! All 32 degree checks, each evaluated by the kernel (`decide +kernel`). -/

namespace MathSpark

theorem checkDeg_all : ∀ d, d < 32 → checkDeg d = true
  | 0, _ => Deg.checkDeg_0
  | 1, _ => Deg.checkDeg_1
  | 2, _ => Deg.checkDeg_2
  | 3, _ => Deg.checkDeg_3
  | 4, _ => Deg.checkDeg_4
  | 5, _ => Deg.checkDeg_5
  | 6, _ => Deg.checkDeg_6
  | 7, _ => Deg.checkDeg_7
  | 8, _ => Deg.checkDeg_8
  | 9, _ => Deg.checkDeg_9
  | 10, _ => Deg.checkDeg_10
  | 11, _ => Deg.checkDeg_11
  | 12, _ => Deg.checkDeg_12
  | 13, _ => Deg.checkDeg_13
  | 14, _ => Deg.checkDeg_14
  | 15, _ => Deg.checkDeg_15
  | 16, _ => Deg.checkDeg_16
  | 17, _ => Deg.checkDeg_17
  | 18, _ => Deg.checkDeg_18
  | 19, _ => Deg.checkDeg_19
  | 20, _ => Deg.checkDeg_20
  | 21, _ => Deg.checkDeg_21
  | 22, _ => Deg.checkDeg_22
  | 23, _ => Deg.checkDeg_23
  | 24, _ => Deg.checkDeg_24
  | 25, _ => Deg.checkDeg_25
  | 26, _ => Deg.checkDeg_26
  | 27, _ => Deg.checkDeg_27
  | 28, _ => Deg.checkDeg_28
  | 29, _ => Deg.checkDeg_29
  | 30, _ => Deg.checkDeg_30
  | 31, _ => Deg.checkDeg_31
  | _ + 32, h => absurd h (by omega)

end MathSpark
