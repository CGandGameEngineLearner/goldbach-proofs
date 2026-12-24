import Mathlib
import Conjectures.CenterManuscripts.MazurRemainingOrders.NEval1

/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingCertificateEval2.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

namespace MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal

private lemma eval_8 (d : ℚ) : EvalCertificate d 8 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_9 (d : ℚ) : EvalCertificate d 9 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_10 (d : ℚ) : EvalCertificate d 10 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_11 (d : ℚ) : EvalCertificate d 11 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

theorem evalBlock2 (d : ℚ) (i : Fin 4) :
    EvalCertificate d ((i : ℚ) + 8) := by
  fin_cases i
  · (convert eval_8 d using 1; norm_num)
  · (convert eval_9 d using 1; norm_num)
  · (convert eval_10 d using 1; norm_num)
  · (convert eval_11 d using 1; norm_num)

end MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal
