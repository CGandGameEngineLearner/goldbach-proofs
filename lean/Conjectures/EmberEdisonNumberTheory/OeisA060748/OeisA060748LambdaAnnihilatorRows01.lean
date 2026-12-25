import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicSearchCompact
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaAnnihilatorData

/-! The local matrix rows for total classes with first exponents `0` and `1`. -/

namespace OEIS.A060748

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem lambdaCompactRowCheck_01 (c d : Fin 3) :
    (lambdaClasses.all fun b =>
      lambdaClassCubicSolubleCompact (0, 1, c, d) b ==
        lambdaAnnihilatorTest (0, 1, c, d) b) = true := by
  revert c d
  decide +kernel

end OEIS.A060748

#print axioms OEIS.A060748.lambdaCompactRowCheck_01
