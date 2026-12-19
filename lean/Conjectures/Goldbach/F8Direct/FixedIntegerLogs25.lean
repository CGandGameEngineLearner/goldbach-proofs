import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs24

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log1201 : Contains FixedConstants.scale ⟨1995913676176670,1995913677865534⟩
    (Real.log (1201:ℝ)) := by
  exact FixedPrimeLogs.log1201

theorem log1202 : Contains FixedConstants.scale ⟨1996147945270780,1996147948085544⟩
    (Real.log (1202:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 601)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1801044359357333,1801044360989901⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log601

end F8Direct.FixedIntegerLogs
