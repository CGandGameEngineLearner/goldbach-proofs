import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicSearchCompact
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaAnnihilatorData

/-! The local matrix rows for total classes with first exponents `1` and `1`. -/

namespace OEIS.A060748

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem lambdaCompactRowCheck_11 (c d : Fin 3) :
    (lambdaClasses.all fun b =>
      lambdaClassCubicSolubleCompact (1, 1, c, d) b ==
        lambdaAnnihilatorTest (1, 1, c, d) b) = true := by
  revert c d
  decide +kernel

end OEIS.A060748

#print axioms OEIS.A060748.lambdaCompactRowCheck_11
