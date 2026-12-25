import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U40
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U46
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U51

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB23.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NDouble === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingCertificate.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenDoublingCertificate

private theorem eval_fin (d : ℚ) (i : Fin 29) :
    Internal.EvalCertificate d (i : ℚ) := by
  fin_cases i
  · (convert Internal.evalBlock0 d (0 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock0 d (1 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock0 d (2 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock0 d (3 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock1 d (0 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock1 d (1 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock1 d (2 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock1 d (3 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock2 d (0 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock2 d (1 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock2 d (2 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock2 d (3 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock3 d (0 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock3 d (1 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock3 d (2 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock3 d (3 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock4 d (0 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock4 d (1 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock4 d (2 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock4 d (3 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock5 d (0 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock5 d (1 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock5 d (2 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock5 d (3 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock6 d (0 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock6 d (1 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock6 d (2 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock6 d (3 : Fin 4) using 1; norm_num)
  · (convert Internal.evalBlock7 d (0 : Fin 1) using 1; norm_num)

theorem polynomial_identity (d : ℚ) :
    veluXHomogeneousPolynomial d (sourceDoubleXPolynomial d)
        (sourceCompletedCubicPolynomial d) =
      doubleXHomogeneousPolynomial (orderSevenQuotient d)
        (veluXPolynomial d) (kernelPolynomial d ^ 2) := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq
    _ _ (f := fun i : Fin 29 ↦ (i : ℚ))
  · intro i j hij
    apply Fin.ext
    exact Nat.cast_injective hij
  · intro i
    exact eval_fin d i
  · simp only [Fintype.card_fin]
    have hl := Internal.left_degree d
    have hr := Internal.right_degree d
    omega

end MazurTorsion.Kubert.OrderSevenDoublingCertificate

/- MazurTorsion/Kubert/OrderSevenIsogenyDoubling.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

private abbrev orderSevenVeluA6 := OrderSevenDoublingSpecialization.a₆
private abbrev orderSevenVeluA5 := OrderSevenDoublingSpecialization.a₅
private abbrev orderSevenVeluA4 := OrderSevenDoublingSpecialization.a₄
private abbrev orderSevenVeluA3 := OrderSevenDoublingSpecialization.a₃
private abbrev orderSevenVeluA2 := OrderSevenDoublingSpecialization.a₂
private abbrev orderSevenVeluA1 := OrderSevenDoublingSpecialization.a₁
private abbrev orderSevenVeluA0 := OrderSevenDoublingSpecialization.a₀

def orderSevenVeluXNumeratorHomogeneous
    {R : Type*} [CommRing R] (d u v : R) : R :=
  u ^ 7 - 2 * d * (d - 1) * (d + 1) * u ^ 6 * v +
    d * (d - 1) *
      (d ^ 5 + 2 * d ^ 4 - 3 * d ^ 3 + 5 * d ^ 2 - 7 * d + 1) *
        u ^ 5 * v ^ 2 -
    d ^ 3 * (d - 1) ^ 2 *
      (6 * d ^ 4 - 9 * d ^ 3 + 12 * d ^ 2 - 13 * d - 1) *
        u ^ 4 * v ^ 3 +
    d ^ 4 * (d - 1) ^ 3 *
      (d ^ 5 + d ^ 4 + 4 * d ^ 3 - 8 * d ^ 2 - 7 * d - 1) *
        u ^ 3 * v ^ 4 -
    d ^ 6 * (d - 1) ^ 4 * (d + 1) *
      (3 * d ^ 2 - 5 * d - 3) * u ^ 2 * v ^ 5 +
    d ^ 8 * (d - 1) ^ 5 * (d ^ 2 - 3 * d - 3) * u * v ^ 6 +
    d ^ 10 * (d - 1) ^ 6 * v ^ 7

def orderSevenVeluDifferentialNumeratorHomogeneous
    {R : Type*} [CommRing R] (d u v : R) : R :=
  u ^ 9 - 3 * d * (d - 1) * (d + 1) * u ^ 8 * v -
    d * (d - 1) *
      (d ^ 5 - 2 * d ^ 4 - 12 * d ^ 3 + 14 * d ^ 2 - 3 * d + 1) *
        u ^ 7 * v ^ 2 -
    d ^ 2 * (d - 1) ^ 2 *
      (d ^ 6 - 9 * d ^ 5 + 25 * d ^ 4 - 22 * d ^ 3 +
        16 * d ^ 2 - 4 * d + 1) * u ^ 6 * v ^ 3 +
    3 * d ^ 4 * (d - 1) ^ 3 *
      (d ^ 4 - 7 * d ^ 3 + 13 * d ^ 2 + 2) * u ^ 5 * v ^ 4 +
    d ^ 5 * (d - 1) ^ 4 *
      (d ^ 6 - 10 * d ^ 5 + 35 * d ^ 4 - 36 * d ^ 3 -
        21 * d ^ 2 - 18 * d - 1) * u ^ 4 * v ^ 5 +
    d ^ 7 * (d - 1) ^ 5 *
      (d ^ 5 - 5 * d ^ 4 - 3 * d ^ 3 + 27 * d ^ 2 +
        30 * d + 5) * u ^ 3 * v ^ 6 +
    3 * d ^ 9 * (d - 1) ^ 6 *
      (d ^ 3 - 2 * d ^ 2 - 8 * d - 3) * u ^ 2 * v ^ 7 -
    d ^ 11 * (d - 1) ^ 7 * (d ^ 2 - 7 * d - 7) * u * v ^ 8 -
    2 * d ^ 13 * (d - 1) ^ 8 * v ^ 9

@[simp] theorem orderSevenVeluXNumeratorHomogeneous_at_one
    (d x : ℚ) :
    orderSevenVeluXNumeratorHomogeneous d x 1 =
      orderSevenVeluXNumerator d x := by
  simp only [orderSevenVeluXNumeratorHomogeneous,
    orderSevenVeluXNumerator]
  ring

@[simp] theorem orderSevenVeluDifferentialNumeratorHomogeneous_at_one
    (d x : ℚ) :
    orderSevenVeluDifferentialNumeratorHomogeneous d x 1 =
      orderSevenVeluDifferentialNumerator d x := by
  simp only [orderSevenVeluDifferentialNumeratorHomogeneous,
    orderSevenVeluDifferentialNumerator]
  ring

private theorem derivativeVeluXHomogeneous_eq
    (d u v : ℚ) :
    OrderSevenDoublingDerivative.veluXHomogeneous
        (orderSevenVeluA6 d) (orderSevenVeluA5 d)
        (orderSevenVeluA4 d) (orderSevenVeluA3 d)
        (orderSevenVeluA2 d) (orderSevenVeluA1 d)
        (orderSevenVeluA0 d) u v =
      orderSevenVeluXNumeratorHomogeneous d u v := by
  simp only [OrderSevenDoublingDerivative.veluXHomogeneous,
    orderSevenVeluXNumeratorHomogeneous, orderSevenVeluA6,
    orderSevenVeluA5, orderSevenVeluA4, orderSevenVeluA3,
    orderSevenVeluA2, orderSevenVeluA1, orderSevenVeluA0,
    OrderSevenDoublingSpecialization.a₆,
    OrderSevenDoublingSpecialization.a₅,
    OrderSevenDoublingSpecialization.a₄,
    OrderSevenDoublingSpecialization.a₃,
    OrderSevenDoublingSpecialization.a₂,
    OrderSevenDoublingSpecialization.a₁,
    OrderSevenDoublingSpecialization.a₀]
  ring

private theorem derivativeVeluDifferentialHomogeneous_eq
    (d u v : ℚ) :
    OrderSevenDoublingDerivative.veluDifferentialHomogeneous
        (orderSevenVeluA6 d) (orderSevenVeluA5 d)
        (orderSevenVeluA4 d) (orderSevenVeluA3 d)
        (orderSevenVeluA2 d) (orderSevenVeluA1 d)
        (orderSevenVeluA0 d) (orderSevenB d) (orderSevenC d) u v =
      orderSevenVeluDifferentialNumeratorHomogeneous d u v := by
  simp only [OrderSevenDoublingDerivative.veluDifferentialHomogeneous,
    OrderSevenDoublingDerivative.veluXHomogeneous,
    OrderSevenDoublingDerivative.kernelHomogeneous,
    orderSevenVeluDifferentialNumeratorHomogeneous, orderSevenVeluA6,
    orderSevenVeluA5, orderSevenVeluA4, orderSevenVeluA3,
    orderSevenVeluA2, orderSevenVeluA1, orderSevenVeluA0,
    OrderSevenDoublingSpecialization.a₆,
    OrderSevenDoublingSpecialization.a₅,
    OrderSevenDoublingSpecialization.a₄,
    OrderSevenDoublingSpecialization.a₃,
    OrderSevenDoublingSpecialization.a₂,
    OrderSevenDoublingSpecialization.a₁,
    OrderSevenDoublingSpecialization.a₀,
    orderSevenB, orderSevenC]
  ring

private theorem orderSevenVeluX_double_homogeneous (d x : ℚ) :
    orderSevenVeluXNumeratorHomogeneous d
        (Doubling.xNumerator (orderSevenFamily d) x)
        (Doubling.completedCubic (orderSevenFamily d) x) =
      Doubling.xNumeratorHomogeneous (orderSevenQuotient d)
        (orderSevenVeluXNumerator d x)
        (orderSevenKernelPolynomial d x ^ 2) := by
  have h := congrArg (Polynomial.eval x)
    (OrderSevenDoublingCertificate.polynomial_identity d)
  simpa [OrderSevenDoublingCertificate.veluXHomogeneousPolynomial,
    OrderSevenDoublingCertificate.sourceDoubleXPolynomial,
    OrderSevenDoublingCertificate.sourceCompletedCubicPolynomial,
    OrderSevenDoublingCertificate.doubleXHomogeneousPolynomial,
    OrderSevenDoublingCertificate.veluXPolynomial,
    OrderSevenDoublingCertificate.kernelPolynomial,
    orderSevenVeluXNumeratorHomogeneous,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    Doubling.xNumerator, Doubling.completedCubic,
    Doubling.xNumeratorHomogeneous] using h

private theorem derivative_doubleX_certificate (d : ℚ) :
    OrderSevenDoublingDerivative.composedVeluX
        (orderSevenVeluA6 d) (orderSevenVeluA5 d)
        (orderSevenVeluA4 d) (orderSevenVeluA3 d)
        (orderSevenVeluA2 d) (orderSevenVeluA1 d)
        (orderSevenVeluA0 d) (orderSevenFamily d) =
      OrderSevenDoublingDerivative.targetDoubleX
        (orderSevenQuotient d)
        (orderSevenVeluA6 d) (orderSevenVeluA5 d)
        (orderSevenVeluA4 d) (orderSevenVeluA3 d)
        (orderSevenVeluA2 d) (orderSevenVeluA1 d)
        (orderSevenVeluA0 d) (orderSevenB d) (orderSevenC d) := by
  apply Polynomial.funext
  intro x
  have h := orderSevenVeluX_double_homogeneous d x
  simpa only [OrderSevenDoublingDerivative.composedVeluX,
    OrderSevenDoublingDerivative.targetDoubleX,
    OrderSevenDoublingDerivative.sourceDoubleX,
    OrderSevenDoublingDerivative.sourceCompletedCubic,
    OrderSevenDoublingDerivative.baseVeluX,
    OrderSevenDoublingDerivative.baseKernel,
    OrderSevenDoublingDerivative.eval_veluXPolynomial,
    OrderSevenDoublingDerivative.eval_doubleXPolynomial,
    OrderSevenDoublingDerivative.eval_completedCubicPolynomial,
    OrderSevenDoublingDerivative.eval_kernelPolynomial,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
    Doubling.xNumeratorHomogeneous_at_one,
    Doubling.completedCubicHomogeneous_at_one,
    derivativeVeluXHomogeneous_eq,
    orderSevenVeluXNumeratorHomogeneous_at_one,
    OrderSevenDoublingDerivative.kernelHomogeneous,
    orderSevenKernelPolynomial, mul_one] using h

private theorem orderSevenVeluX_double_homogeneous_of_abscissa
    (d x x₂ : ℚ)
    (hx₂ : Doubling.xNumerator (orderSevenFamily d) x =
      x₂ * Doubling.completedCubic (orderSevenFamily d) x) :
    orderSevenVeluXNumerator d x₂ *
        Doubling.completedCubic (orderSevenFamily d) x ^ 7 =
      Doubling.xNumeratorHomogeneous (orderSevenQuotient d)
        (orderSevenVeluXNumerator d x)
        (orderSevenKernelPolynomial d x ^ 2) := by
  rw [← orderSevenVeluXNumeratorHomogeneous_at_one]
  calc
    orderSevenVeluXNumeratorHomogeneous d x₂ 1 *
          Doubling.completedCubic (orderSevenFamily d) x ^ 7 =
        orderSevenVeluXNumeratorHomogeneous d
          (x₂ * Doubling.completedCubic (orderSevenFamily d) x)
          (Doubling.completedCubic (orderSevenFamily d) x) := by
      simp only [orderSevenVeluXNumeratorHomogeneous]
      ring
    _ = orderSevenVeluXNumeratorHomogeneous d
          (Doubling.xNumerator (orderSevenFamily d) x)
          (Doubling.completedCubic (orderSevenFamily d) x) := by
      rw [hx₂]
    _ = Doubling.xNumeratorHomogeneous (orderSevenQuotient d)
          (orderSevenVeluXNumerator d x)
          (orderSevenKernelPolynomial d x ^ 2) :=
      orderSevenVeluX_double_homogeneous d x

private theorem orderSeven_kernel_double_certificate (d x : ℚ) :
    let H := Doubling.completedCubic (orderSevenFamily d) x
    let p := Doubling.xNumerator (orderSevenFamily d) x
    p * (p - orderSevenB d * H) * (p - orderSevenC d * H) =
      orderSevenKernelPolynomial d x *
        orderSevenVeluDifferentialNumerator d x := by
  simp only [Doubling.completedCubic, Doubling.xNumerator,
    orderSevenVeluDifferentialNumerator,
    orderSevenFamily, orderSevenB, orderSevenC, tateNormalCurve,
    orderSevenKernelPolynomial, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

private theorem orderSevenVeluDifferential_double_homogeneous
    (d x : ℚ)
    (hK : orderSevenKernelPolynomial d x ≠ 0)
    (hN : orderSevenVeluDifferentialNumerator d x ≠ 0) :
    orderSevenVeluDifferentialNumeratorHomogeneous d
        (Doubling.xNumerator (orderSevenFamily d) x)
        (Doubling.completedCubic (orderSevenFamily d) x) *
          Doubling.completedYNumerator (orderSevenFamily d) x =
      Doubling.completedYNumeratorHomogeneous (orderSevenQuotient d)
        (orderSevenVeluXNumerator d x)
        (orderSevenKernelPolynomial d x ^ 2) := by
  have hK' :
      (OrderSevenDoublingDerivative.baseKernel
        (orderSevenB d) (orderSevenC d)).eval x ≠ 0 := by
    simpa [OrderSevenDoublingDerivative.baseKernel,
      OrderSevenDoublingDerivative.kernelPolynomial,
      OrderSevenDoublingDerivative.kernelHomogeneous,
      orderSevenKernelPolynomial] using hK
  have hN' :
      (OrderSevenDoublingDerivative.baseVeluDifferential
        (orderSevenVeluA6 d) (orderSevenVeluA5 d)
        (orderSevenVeluA4 d) (orderSevenVeluA3 d)
        (orderSevenVeluA2 d) (orderSevenVeluA1 d)
        (orderSevenVeluA0 d) (orderSevenB d) (orderSevenC d)).eval x ≠ 0 := by
    rw [OrderSevenDoublingSpecialization.baseVeluDifferential_eq]
    simpa using hN
  have h := OrderSevenDoublingDerivative.vertical_at_point
    (orderSevenVeluA6 d) (orderSevenVeluA5 d)
    (orderSevenVeluA4 d) (orderSevenVeluA3 d)
    (orderSevenVeluA2 d) (orderSevenVeluA1 d)
    (orderSevenVeluA0 d) (orderSevenB d) (orderSevenC d)
    (orderSevenFamily d) (orderSevenQuotient d) x
    (derivative_doubleX_certificate d)
    (OrderSevenDoublingSpecialization.kernel_polynomial_identity d)
    (OrderSevenDoublingSpecialization.landing_polynomial_identity d)
    hK' hN'
  have h' := h
  simp only [OrderSevenDoublingDerivative.composedVeluDifferential,
    OrderSevenDoublingDerivative.sourceDoubleX,
    OrderSevenDoublingDerivative.sourceCompletedCubic,
    OrderSevenDoublingDerivative.sourceDoubleCompletedY,
    OrderSevenDoublingDerivative.targetDoubleCompletedY,
    OrderSevenDoublingDerivative.baseVeluX,
    OrderSevenDoublingDerivative.baseKernel,
    OrderSevenDoublingDerivative.eval_veluDifferentialPolynomial,
    OrderSevenDoublingDerivative.eval_doubleXPolynomial,
    OrderSevenDoublingDerivative.eval_completedCubicPolynomial,
    OrderSevenDoublingDerivative.eval_doubleCompletedYPolynomial,
    OrderSevenDoublingDerivative.eval_veluXPolynomial,
    OrderSevenDoublingDerivative.eval_kernelPolynomial,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
    Doubling.xNumeratorHomogeneous_at_one,
    Doubling.completedCubicHomogeneous_at_one,
    Doubling.completedYNumeratorHomogeneous_at_one] at h'
  rw [derivativeVeluDifferentialHomogeneous_eq,
    derivativeVeluXHomogeneous_eq] at h'
  simpa [OrderSevenDoublingDerivative.kernelHomogeneous,
    orderSevenKernelPolynomial] using h'

private theorem orderSevenVeluDifferential_double_homogeneous_of_abscissa
    (d x x₂ : ℚ)
    (hx₂ : Doubling.xNumerator (orderSevenFamily d) x =
      x₂ * Doubling.completedCubic (orderSevenFamily d) x)
    (hK : orderSevenKernelPolynomial d x ≠ 0)
    (hN : orderSevenVeluDifferentialNumerator d x ≠ 0) :
    orderSevenVeluDifferentialNumerator d x₂ *
          Doubling.completedCubic (orderSevenFamily d) x ^ 9 *
        Doubling.completedYNumerator (orderSevenFamily d) x =
      Doubling.completedYNumeratorHomogeneous (orderSevenQuotient d)
        (orderSevenVeluXNumerator d x)
        (orderSevenKernelPolynomial d x ^ 2) := by
  rw [← orderSevenVeluDifferentialNumeratorHomogeneous_at_one]
  calc
    orderSevenVeluDifferentialNumeratorHomogeneous d x₂ 1 *
          Doubling.completedCubic (orderSevenFamily d) x ^ 9 *
        Doubling.completedYNumerator (orderSevenFamily d) x =
      orderSevenVeluDifferentialNumeratorHomogeneous d
          (x₂ * Doubling.completedCubic (orderSevenFamily d) x)
          (Doubling.completedCubic (orderSevenFamily d) x) *
        Doubling.completedYNumerator (orderSevenFamily d) x := by
      simp only [orderSevenVeluDifferentialNumeratorHomogeneous]
      ring
    _ = orderSevenVeluDifferentialNumeratorHomogeneous d
          (Doubling.xNumerator (orderSevenFamily d) x)
          (Doubling.completedCubic (orderSevenFamily d) x) *
        Doubling.completedYNumerator (orderSevenFamily d) x := by
      rw [hx₂]
    _ = Doubling.completedYNumeratorHomogeneous (orderSevenQuotient d)
          (orderSevenVeluXNumerator d x)
          (orderSevenKernelPolynomial d x ^ 2) :=
      orderSevenVeluDifferential_double_homogeneous d x hK hN

private theorem kernelPolynomial_at_double
    {b c H p x₂ K N : ℚ}
    (hp : p = x₂ * H)
    (hcert : p * (p - b * H) * (p - c * H) = K * N) :
    x₂ * (x₂ - b) * (x₂ - c) * H ^ 3 = K * N := by
  rw [hp] at hcert
  linear_combination hcert

private theorem quotient_doubleX_of_homogeneous
    {H F₂ K₂ K N PhiT : ℚ}
    (hH : H ≠ 0) (hK : K ≠ 0) (hN : N ≠ 0) (hK₂ : K₂ ≠ 0)
    (hkernel : K₂ * H ^ 3 = K * N)
    (hhom : F₂ * H ^ 7 = PhiT) :
    F₂ / K₂ ^ 2 =
      (PhiT / K ^ 8) / ((N / K ^ 3) ^ 2 * H) := by
  field_simp [hH, hK, hN, hK₂]
  have hkernel₂ : K₂ ^ 2 * H ^ 6 = K ^ 2 * N ^ 2 := by
    calc
      K₂ ^ 2 * H ^ 6 = (K₂ * H ^ 3) ^ 2 := by ring
      _ = (K * N) ^ 2 := by rw [hkernel]
      _ = K ^ 2 * N ^ 2 := by ring
  calc
    F₂ * K ^ 2 * N ^ 2 * H = F₂ * (K ^ 2 * N ^ 2) * H := by ring
    _ = F₂ * (K₂ ^ 2 * H ^ 6) * H := by rw [← hkernel₂]
    _ = K₂ ^ 2 * (F₂ * H ^ 7) := by ring
    _ = K₂ ^ 2 * PhiT := by rw [hhom]

private theorem quotient_doubleCompletedY_of_homogeneous
    {V H R V₂ N₂ K₂ K N RT : ℚ}
    (hV : V ≠ 0) (hK : K ≠ 0) (hN : N ≠ 0) (hK₂ : K₂ ≠ 0)
    (hH : H = V ^ 2)
    (hsource : V ^ 3 * V₂ = R)
    (hkernel : K₂ * H ^ 3 = K * N)
    (hhom : N₂ * H ^ 9 * R = RT) :
    (N₂ / K₂ ^ 3) * V₂ =
      (RT / K ^ 12) / ((N / K ^ 3 * V) ^ 3) := by
  field_simp [hV, hK, hN, hK₂]
  rw [hH] at hkernel hhom
  have hkernel₃ : K₂ ^ 3 * V ^ 18 = K ^ 3 * N ^ 3 := by
    calc
      K₂ ^ 3 * V ^ 18 = (K₂ * (V ^ 2) ^ 3) ^ 3 := by ring
      _ = (K * N) ^ 3 := by rw [hkernel]
      _ = K ^ 3 * N ^ 3 := by ring
  calc
    N₂ * V₂ * K ^ 3 * N ^ 3 * V ^ 3 =
        N₂ * V₂ * (K ^ 3 * N ^ 3) * V ^ 3 := by ring
    _ = N₂ * V₂ * (K₂ ^ 3 * V ^ 18) * V ^ 3 := by
      rw [← hkernel₃]
    _ = K₂ ^ 3 * (N₂ * V ^ 18 * (V ^ 3 * V₂)) := by ring
    _ = K₂ ^ 3 * (N₂ * V ^ 18 * R) := by rw [hsource]
    _ = K₂ ^ 3 * RT := by
      rw [← hhom]
      ring

private theorem xNumerator_div_square
    (W : WeierstrassCurve ℚ) {u k : ℚ} (hk : k ≠ 0) :
    Doubling.xNumerator W (u / k ^ 2) =
      Doubling.xNumeratorHomogeneous W u (k ^ 2) / k ^ 8 := by
  simp only [Doubling.xNumerator, Doubling.xNumeratorHomogeneous]
  field_simp [hk]

private theorem completedYNumerator_div_square
    (W : WeierstrassCurve ℚ) {u k : ℚ} (hk : k ≠ 0) :
    Doubling.completedYNumerator W (u / k ^ 2) =
      Doubling.completedYNumeratorHomogeneous W u (k ^ 2) /
        k ^ 12 := by
  simp only [Doubling.completedYNumerator,
    Doubling.completedYNumeratorHomogeneous]
  field_simp [hk]

private theorem two_nsmul_ne_zero_of_order_fortyNine
    {G : Type*} [AddCommGroup G] {P : G}
    (hP : addOrderOf P = 49) :
    (2 : ℕ) • P ≠ 0 := by
  intro hzero
  have hdvd : (49 : ℕ) ∣ 2 := by
    rw [← hP]
    exact addOrderOf_dvd_of_nsmul_eq_zero hzero
  norm_num at hdvd

private def OrderSevenDoublingCoordinates (d x y : ℚ) : Prop :=
  let W := (orderSevenFamily d).toAffine
  let Wq := (orderSevenQuotient d).toAffine
  let m := W.slope x x y y
  let x₂ := W.addX x x m
  let y₂ := W.addY x x y m
  let X := orderSevenVeluX d x
  let Y := orderSevenVeluY d x y
  let M := Wq.slope X X Y Y
  let X₂ := Wq.addX X X M
  let Y₂ := Wq.addY X X Y M
  orderSevenVeluX d x₂ = X₂ ∧
    2 * orderSevenVeluY d x₂ y₂ +
        Wq.a₁ * orderSevenVeluX d x₂ + Wq.a₃ =
      2 * Y₂ + Wq.a₁ * X₂ + Wq.a₃

private theorem orderSevenVeluPoint_two_nsmul_of_coordinates
    {d x y x₂ y₂ : ℚ} [(orderSevenFamily d).IsElliptic]
    (hP : (orderSevenFamily d).toAffine.Nonsingular x y)
    (hP₂ : (orderSevenFamily d).toAffine.Nonsingular x₂ y₂)
    (hx0 : x ≠ 0) (hxb : x ≠ orderSevenB d)
    (hxc : x ≠ orderSevenC d)
    (hx0₂ : x₂ ≠ 0) (hxb₂ : x₂ ≠ orderSevenB d)
    (hxc₂ : x₂ ≠ orderSevenC d)
    (hcompletedY :
      2 * orderSevenVeluY d x y +
          (orderSevenQuotient d).toAffine.a₁ * orderSevenVeluX d x +
          (orderSevenQuotient d).toAffine.a₃ ≠ 0)
    (hX : orderSevenVeluX d x₂ =
      (orderSevenQuotient d).toAffine.addX
        (orderSevenVeluX d x) (orderSevenVeluX d x)
        ((orderSevenQuotient d).toAffine.slope
          (orderSevenVeluX d x) (orderSevenVeluX d x)
          (orderSevenVeluY d x y) (orderSevenVeluY d x y)))
    (hcompleted :
      2 * orderSevenVeluY d x₂ y₂ +
          (orderSevenQuotient d).toAffine.a₁ * orderSevenVeluX d x₂ +
          (orderSevenQuotient d).toAffine.a₃ =
        2 * (orderSevenQuotient d).toAffine.addY
            (orderSevenVeluX d x) (orderSevenVeluX d x)
            (orderSevenVeluY d x y)
            ((orderSevenQuotient d).toAffine.slope
              (orderSevenVeluX d x) (orderSevenVeluX d x)
              (orderSevenVeluY d x y) (orderSevenVeluY d x y)) +
          (orderSevenQuotient d).toAffine.a₁ *
            (orderSevenQuotient d).toAffine.addX
              (orderSevenVeluX d x) (orderSevenVeluX d x)
              ((orderSevenQuotient d).toAffine.slope
                (orderSevenVeluX d x) (orderSevenVeluX d x)
                (orderSevenVeluY d x y) (orderSevenVeluY d x y)) +
          (orderSevenQuotient d).toAffine.a₃) :
    orderSevenVeluPoint hP₂ hx0₂ hxb₂ hxc₂ =
      (2 : ℕ) • orderSevenVeluPoint hP hx0 hxb hxc := by
  have hYne : orderSevenVeluY d x y ≠
      (orderSevenQuotient d).toAffine.negY
        (orderSevenVeluX d x) (orderSevenVeluY d x y) := by
    intro hY
    apply hcompletedY
    simp only [WeierstrassCurve.Affine.negY] at hY
    linear_combination hY
  rw [two_nsmul]
  simp only [orderSevenVeluPoint]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hYne]
  apply WeierstrassCurve.Affine.Point.some_eq_some
    (orderSevenQuotient d)
  · exact hX
  · linear_combination
      (1 / 2 : ℚ) * hcompleted -
        ((orderSevenQuotient d).toAffine.a₁ / 2) * hX

private theorem orderSevenPointMap_two_nsmul_of_order_fortyNine_affine
    {d x y : ℚ} [(orderSevenFamily d).IsElliptic]
    (hP : (orderSevenFamily d).toAffine.Nonsingular x y)
    (horder : addOrderOf
      (WeierstrassCurve.Affine.Point.some x y hP :
        (orderSevenFamily d).toAffine.Point) = 49)
    (hcoordinates : OrderSevenDoublingCoordinates d x y) :
    orderSevenPointMap d
        ((2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y hP :
          (orderSevenFamily d).toAffine.Point)) =
      (2 : ℕ) • orderSevenPointMap d
        (WeierstrassCurve.Affine.Point.some x y hP) := by
  let W := (orderSevenFamily d).toAffine
  let m := W.slope x x y y
  let x₂ := W.addX x x m
  let y₂ := W.addY x x y m
  have htwo_ne :
      (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y hP :
        (orderSevenFamily d).toAffine.Point) ≠ 0 :=
    two_nsmul_ne_zero_of_order_fortyNine horder
  have hy : y ≠ W.negY x y := by
    intro hy
    apply htwo_ne
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
  let hP₂ : (orderSevenFamily d).toAffine.Nonsingular x₂ y₂ :=
    W.nonsingular_add hP hP (fun hxy ↦ hy hxy.2)
  have hadd :
      (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y hP :
          (orderSevenFamily d).toAffine.Point) =
        WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ := by
    rw [two_nsmul,
      WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  have horder₂ : addOrderOf
      (WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ :
        (orderSevenFamily d).toAffine.Point) = 49 := by
    rw [← hadd, addOrderOf_nsmul'
      (WeierstrassCurve.Affine.Point.some x y hP) (by norm_num), horder]
    norm_num
  have hx := not_orderSevenKernelX_of_order_fortyNine hP horder
  have hx₂ := not_orderSevenKernelX_of_order_fortyNine hP₂ horder₂
  have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
  have hxb : x ≠ orderSevenB d :=
    fun h ↦ hx (Or.inr (Or.inl h))
  have hxc : x ≠ orderSevenC d :=
    fun h ↦ hx (Or.inr (Or.inr h))
  have hx0₂ : x₂ ≠ 0 := fun h ↦ hx₂ (Or.inl h)
  have hxb₂ : x₂ ≠ orderSevenB d :=
    fun h ↦ hx₂ (Or.inr (Or.inl h))
  have hxc₂ : x₂ ≠ orderSevenC d :=
    fun h ↦ hx₂ (Or.inr (Or.inr h))
  have hK : orderSevenKernelPolynomial d x ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx0 (sub_ne_zero.mpr hxb))
      (sub_ne_zero.mpr hxc)
  have hK₂ : orderSevenKernelPolynomial d x₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx0₂ (sub_ne_zero.mpr hxb₂))
      (sub_ne_zero.mpr hxc₂)
  have hv : 2 * y + (orderSevenFamily d).a₁ * x +
      (orderSevenFamily d).a₃ ≠ 0 := by
    intro hv
    apply hy
    simp only [W, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.toAffine]
    linarith
  have hH : Doubling.completedCubic (orderSevenFamily d) x ≠ 0 := by
    rw [Doubling.completedCubic_eq_completedY_sq
      (orderSevenFamily d) hP.1]
    exact pow_ne_zero 2 hv
  have hp : Doubling.xNumerator (orderSevenFamily d) x =
      x₂ * Doubling.completedCubic (orderSevenFamily d) x :=
    (Doubling.addX_self_mul_completedCubic
      (orderSevenFamily d) hP.1 hv).symm
  have hkernel :
      orderSevenKernelPolynomial d x₂ *
          Doubling.completedCubic (orderSevenFamily d) x ^ 3 =
        orderSevenKernelPolynomial d x *
          orderSevenVeluDifferentialNumerator d x := by
    exact kernelPolynomial_at_double hp
      (orderSeven_kernel_double_certificate d x)
  have hN : orderSevenVeluDifferentialNumerator d x ≠ 0 := by
    intro hN
    have hleft : orderSevenKernelPolynomial d x₂ *
        Doubling.completedCubic (orderSevenFamily d) x ^ 3 ≠ 0 :=
      mul_ne_zero hK₂ (pow_ne_zero 3 hH)
    apply hleft
    rw [hkernel, hN, mul_zero]
  have hdiff : orderSevenVeluDifferential d x ≠ 0 := by
    rw [orderSevenVeluDifferential_eq_div hx0 hxb hxc]
    exact div_ne_zero hN (pow_ne_zero 3 hK)
  have hcompletedY :
      2 * orderSevenVeluY d x y +
          (orderSevenQuotient d).toAffine.a₁ * orderSevenVeluX d x +
          (orderSevenQuotient d).toAffine.a₃ ≠ 0 := by
    rw [orderSevenVelu_completedY]
    exact mul_ne_zero hdiff hv
  obtain ⟨hX, hcompleted⟩ := hcoordinates
  rw [hadd, orderSevenPointMap_some_of_not_kernelX hP₂ hx₂,
    orderSevenPointMap_some_of_not_kernelX hP hx]
  exact orderSevenVeluPoint_two_nsmul_of_coordinates hP hP₂
    hx0 hxb hxc hx0₂ hxb₂ hxc₂ hcompletedY hX hcompleted

private theorem orderSevenPointMap_two_nsmul_of_order_fortyNine_of_coordinates
    {d : ℚ} [(orderSevenFamily d).IsElliptic]
    (hcoordinates : ∀ {x y : ℚ}
      (hP : (orderSevenFamily d).toAffine.Nonsingular x y),
      addOrderOf
          (WeierstrassCurve.Affine.Point.some x y hP :
            (orderSevenFamily d).toAffine.Point) = 49 →
        OrderSevenDoublingCoordinates d x y)
    {Q : (orderSevenFamily d).toAffine.Point}
    (hQ : addOrderOf Q = 49) :
    orderSevenPointMap d ((2 : ℕ) • Q) =
      (2 : ℕ) • orderSevenPointMap d Q := by
  cases Q with
  | zero =>
      have hfalse : (1 : ℕ) = 49 := by
        rw [← hQ]
        exact (addOrderOf_zero
          (G := (orderSevenFamily d).toAffine.Point)).symm
      norm_num at hfalse
  | some x y hP =>
      exact orderSevenPointMap_two_nsmul_of_order_fortyNine_affine
        hP hQ (hcoordinates hP hQ)

private theorem orderSevenVelu_double_coordinates
    {d x y : ℚ} [(orderSevenFamily d).IsElliptic]
    (hP : (orderSevenFamily d).toAffine.Nonsingular x y)
    (horder : addOrderOf
      (WeierstrassCurve.Affine.Point.some x y hP :
        (orderSevenFamily d).toAffine.Point) = 49) :
    OrderSevenDoublingCoordinates d x y := by
  let W := orderSevenFamily d
  let Wq := orderSevenQuotient d
  let m := W.toAffine.slope x x y y
  let x₂ := W.toAffine.addX x x m
  let y₂ := W.toAffine.addY x x y m
  let X := orderSevenVeluX d x
  let Y := orderSevenVeluY d x y
  let M := Wq.toAffine.slope X X Y Y
  let X₂ := Wq.toAffine.addX X X M
  let Y₂ := Wq.toAffine.addY X X Y M
  change orderSevenVeluX d x₂ = X₂ ∧
    2 * orderSevenVeluY d x₂ y₂ + Wq.a₁ * orderSevenVeluX d x₂ +
        Wq.a₃ = 2 * Y₂ + Wq.a₁ * X₂ + Wq.a₃
  have htwo_ne :
      (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y hP :
        (orderSevenFamily d).toAffine.Point) ≠ 0 :=
    two_nsmul_ne_zero_of_order_fortyNine horder
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    apply htwo_ne
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
  let hP₂ : W.toAffine.Nonsingular x₂ y₂ :=
    W.toAffine.nonsingular_add hP hP (fun hxy ↦ hy hxy.2)
  have hadd :
      (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y hP :
          W.toAffine.Point) =
        WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ := by
    rw [two_nsmul,
      WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  have horder₂ : addOrderOf
      (WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ :
        W.toAffine.Point) = 49 := by
    rw [← hadd, addOrderOf_nsmul'
      (WeierstrassCurve.Affine.Point.some x y hP) (by norm_num), horder]
    norm_num
  have hx := not_orderSevenKernelX_of_order_fortyNine hP horder
  have hx₂ := not_orderSevenKernelX_of_order_fortyNine hP₂ horder₂
  have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
  have hxb : x ≠ orderSevenB d :=
    fun h ↦ hx (Or.inr (Or.inl h))
  have hxc : x ≠ orderSevenC d :=
    fun h ↦ hx (Or.inr (Or.inr h))
  have hx0₂ : x₂ ≠ 0 := fun h ↦ hx₂ (Or.inl h)
  have hxb₂ : x₂ ≠ orderSevenB d :=
    fun h ↦ hx₂ (Or.inr (Or.inl h))
  have hxc₂ : x₂ ≠ orderSevenC d :=
    fun h ↦ hx₂ (Or.inr (Or.inr h))
  let V := 2 * y + W.a₁ * x + W.a₃
  let V₂ := 2 * y₂ + W.a₁ * x₂ + W.a₃
  let H := Doubling.completedCubic W x
  let p := Doubling.xNumerator W x
  let K := orderSevenKernelPolynomial d x
  let K₂ := orderSevenKernelPolynomial d x₂
  let N := orderSevenVeluDifferentialNumerator d x
  let N₂ := orderSevenVeluDifferentialNumerator d x₂
  let F := orderSevenVeluXNumerator d x
  let F₂ := orderSevenVeluXNumerator d x₂
  let PhiT := Doubling.xNumeratorHomogeneous Wq F (K ^ 2)
  let R := Doubling.completedYNumerator W x
  let RT := Doubling.completedYNumeratorHomogeneous Wq F (K ^ 2)
  have hK : K ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hx0 (sub_ne_zero.mpr hxb))
      (sub_ne_zero.mpr hxc)
  have hK₂ : K₂ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hx0₂ (sub_ne_zero.mpr hxb₂))
      (sub_ne_zero.mpr hxc₂)
  have hV : V ≠ 0 := by
    intro hV
    apply hy
    simp only [W, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.toAffine]
    linarith
  have hH_eq : H = V ^ 2 := by
    exact Doubling.completedCubic_eq_completedY_sq W hP.1
  have hH : H ≠ 0 := by
    rw [hH_eq]
    exact pow_ne_zero 2 hV
  have hp : p = x₂ * H := by
    exact (Doubling.addX_self_mul_completedCubic W hP.1 hV).symm
  have hkernel : K₂ * H ^ 3 = K * N := by
    exact kernelPolynomial_at_double hp
      (orderSeven_kernel_double_certificate d x)
  have hN : N ≠ 0 := by
    intro hN
    have hleft : K₂ * H ^ 3 ≠ 0 :=
      mul_ne_zero hK₂ (pow_ne_zero 3 hH)
    apply hleft
    rw [hkernel, hN, mul_zero]
  have hsourceY : V ^ 3 * V₂ = R := by
    exact Doubling.completedY_add_self W hP.1 hV
  have hhomX : F₂ * H ^ 7 = PhiT := by
    exact orderSevenVeluX_double_homogeneous_of_abscissa d x x₂ hp
  have hhomY : N₂ * H ^ 9 * R = RT := by
    exact orderSevenVeluDifferential_double_homogeneous_of_abscissa
      d x x₂ hp hK hN
  have hquotX :
      F₂ / K₂ ^ 2 =
        (PhiT / K ^ 8) / ((N / K ^ 3) ^ 2 * H) :=
    quotient_doubleX_of_homogeneous hH hK hN hK₂ hkernel hhomX
  have hquotY :
      (N₂ / K₂ ^ 3) * V₂ =
        (RT / K ^ 12) / ((N / K ^ 3 * V) ^ 3) :=
    quotient_doubleCompletedY_of_homogeneous hV hK hN hK₂
      hH_eq hsourceY hkernel hhomY
  have hxMap : X = F / K ^ 2 := by
    exact orderSevenVeluX_eq_div hx0 hxb hxc
  have hxMap₂ : orderSevenVeluX d x₂ = F₂ / K₂ ^ 2 := by
    exact orderSevenVeluX_eq_div hx0₂ hxb₂ hxc₂
  have hdiff : orderSevenVeluDifferential d x = N / K ^ 3 := by
    exact orderSevenVeluDifferential_eq_div hx0 hxb hxc
  have hdiff₂ : orderSevenVeluDifferential d x₂ = N₂ / K₂ ^ 3 := by
    exact orderSevenVeluDifferential_eq_div hx0₂ hxb₂ hxc₂
  have hcurveImage : Wq.toAffine.Equation X Y := by
    exact orderSevenVelu_equation hP.1 hx0 hxb hxc
  have himageV : 2 * Y + Wq.a₁ * X + Wq.a₃ = N / K ^ 3 * V := by
    calc
      2 * Y + Wq.a₁ * X + Wq.a₃ =
          orderSevenVeluDifferential d x * V :=
        orderSevenVelu_completedY d x y
      _ = N / K ^ 3 * V := by rw [hdiff]
  have himageV_ne : 2 * Y + Wq.a₁ * X + Wq.a₃ ≠ 0 := by
    rw [himageV]
    exact mul_ne_zero (div_ne_zero hN (pow_ne_zero 3 hK)) hV
  have htargetH :
      Doubling.completedCubic Wq X = (N / K ^ 3) ^ 2 * H := by
    have hsquare := orderSevenVelu_completedSquare hx0 hxb hxc
    change orderSevenVeluDifferential d x ^ 2 * H =
      Doubling.completedCubic Wq X at hsquare
    rw [hdiff] at hsquare
    exact hsquare.symm
  have htargetH_ne : (N / K ^ 3) ^ 2 * H ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (div_ne_zero hN (pow_ne_zero 3 hK))) hH
  have htargetNumerator :
      Doubling.xNumerator Wq X = PhiT / K ^ 8 := by
    rw [hxMap]
    exact xNumerator_div_square Wq hK
  have htargetCompletedYNumerator :
      Doubling.completedYNumerator Wq X = RT / K ^ 12 := by
    rw [hxMap]
    exact completedYNumerator_div_square Wq hK
  have htargetXmul :
      X₂ * Doubling.completedCubic Wq X =
        Doubling.xNumerator Wq X := by
    exact Doubling.addX_self_mul_completedCubic Wq hcurveImage himageV_ne
  have htargetX :
      X₂ = (PhiT / K ^ 8) / ((N / K ^ 3) ^ 2 * H) := by
    apply (eq_div_iff htargetH_ne).2
    calc
      X₂ * ((N / K ^ 3) ^ 2 * H) =
          X₂ * Doubling.completedCubic Wq X := by rw [htargetH]
      _ = Doubling.xNumerator Wq X := htargetXmul
      _ = PhiT / K ^ 8 := htargetNumerator
  have htargetYmul :
      (2 * Y + Wq.a₁ * X + Wq.a₃) ^ 3 *
          (2 * Y₂ + Wq.a₁ * X₂ + Wq.a₃) =
        Doubling.completedYNumerator Wq X := by
    exact Doubling.completedY_add_self Wq hcurveImage himageV_ne
  have htargetY :
      2 * Y₂ + Wq.a₁ * X₂ + Wq.a₃ =
        (RT / K ^ 12) / ((N / K ^ 3 * V) ^ 3) := by
    apply (eq_div_iff (pow_ne_zero 3
      (mul_ne_zero (div_ne_zero hN (pow_ne_zero 3 hK)) hV))).2
    calc
      (2 * Y₂ + Wq.a₁ * X₂ + Wq.a₃) *
          (N / K ^ 3 * V) ^ 3 =
        (2 * Y + Wq.a₁ * X + Wq.a₃) ^ 3 *
          (2 * Y₂ + Wq.a₁ * X₂ + Wq.a₃) := by
            rw [himageV]
            ring
      _ = Doubling.completedYNumerator Wq X := htargetYmul
      _ = RT / K ^ 12 := htargetCompletedYNumerator
  constructor
  · calc
      orderSevenVeluX d x₂ = F₂ / K₂ ^ 2 := hxMap₂
      _ = (PhiT / K ^ 8) / ((N / K ^ 3) ^ 2 * H) := hquotX
      _ = X₂ := htargetX.symm
  · calc
      2 * orderSevenVeluY d x₂ y₂ +
          Wq.a₁ * orderSevenVeluX d x₂ + Wq.a₃ =
        orderSevenVeluDifferential d x₂ * V₂ :=
          orderSevenVelu_completedY d x₂ y₂
      _ = (N₂ / K₂ ^ 3) * V₂ := by rw [hdiff₂]
      _ = (RT / K ^ 12) / ((N / K ^ 3 * V) ^ 3) := hquotY
      _ = 2 * Y₂ + Wq.a₁ * X₂ + Wq.a₃ := htargetY.symm

theorem orderSevenPointMap_two_nsmul_of_order_fortyNine
    {d : ℚ} [(orderSevenFamily d).IsElliptic]
    {Q : (orderSevenFamily d).toAffine.Point}
    (hQ : addOrderOf Q = 49) :
    orderSevenPointMap d ((2 : ℕ) • Q) =
      (2 : ℕ) • orderSevenPointMap d Q := by
  apply orderSevenPointMap_two_nsmul_of_order_fortyNine_of_coordinates
    (fun hP horder ↦ orderSevenVelu_double_coordinates hP horder)
  exact hQ

theorem orderSevenPointMap_seven_nsmul_of_order_fortyNine
    {d : ℚ} [(orderSevenFamily d).IsElliptic]
    {Q : (orderSevenFamily d).toAffine.Point}
    (hQ : addOrderOf Q = 49)
    (hkernel : orderSevenPointMap d ((7 : ℕ) • Q) = 0) :
    orderSevenPointMap d ((7 : ℕ) • Q) =
      (7 : ℕ) • orderSevenPointMap d Q := by
  have h2Q : addOrderOf ((2 : ℕ) • Q) = 49 := by
    rw [addOrderOf_nsmul' Q (by norm_num), hQ]
    norm_num
  have h4Q : addOrderOf ((4 : ℕ) • Q) = 49 := by
    rw [addOrderOf_nsmul' Q (by norm_num), hQ]
    norm_num
  have hdoubleQ :=
    orderSevenPointMap_two_nsmul_of_order_fortyNine hQ
  have hdouble2Q := orderSevenPointMap_two_nsmul_of_order_fortyNine
    (Q := (2 : ℕ) • Q) h2Q
  have hdouble4Q := orderSevenPointMap_two_nsmul_of_order_fortyNine
    (Q := (4 : ℕ) • Q) h4Q
  have hmap4 : orderSevenPointMap d ((4 : ℕ) • Q) =
      (4 : ℕ) • orderSevenPointMap d Q := by
    calc
      orderSevenPointMap d ((4 : ℕ) • Q) =
          orderSevenPointMap d ((2 : ℕ) • ((2 : ℕ) • Q)) := by
            rw [← mul_nsmul]
      _ = (2 : ℕ) • orderSevenPointMap d ((2 : ℕ) • Q) :=
        hdouble2Q
      _ = (2 : ℕ) • ((2 : ℕ) • orderSevenPointMap d Q) := by
        rw [hdoubleQ]
      _ = (4 : ℕ) • orderSevenPointMap d Q := by
        rw [← mul_nsmul]
  have hmap8 : orderSevenPointMap d ((8 : ℕ) • Q) =
      (8 : ℕ) • orderSevenPointMap d Q := by
    calc
      orderSevenPointMap d ((8 : ℕ) • Q) =
          orderSevenPointMap d ((2 : ℕ) • ((4 : ℕ) • Q)) := by
            rw [← mul_nsmul]
      _ = (2 : ℕ) • orderSevenPointMap d ((4 : ℕ) • Q) :=
        hdouble4Q
      _ = (2 : ℕ) • ((4 : ℕ) • orderSevenPointMap d Q) := by
        rw [hmap4]
      _ = (8 : ℕ) • orderSevenPointMap d Q := by
        rw [← mul_nsmul]
  obtain ⟨n, _hn, h7Q⟩ :=
    exists_eq_nsmul_orderSevenOrigin_of_pointMap_eq_zero hkernel
  have hinvariant : orderSevenPointMap d ((8 : ℕ) • Q) =
      orderSevenPointMap d Q := by
    calc
      orderSevenPointMap d ((8 : ℕ) • Q) =
          orderSevenPointMap d (Q + (7 : ℕ) • Q) := by
            congr 2
            abel
      _ = orderSevenPointMap d (Q + n • orderSevenOrigin d) := by
        rw [h7Q]
      _ = orderSevenPointMap d Q :=
        orderSevenPointMap_add_nsmul_origin_of_order_fortyNine hQ n
  have h8image : (8 : ℕ) • orderSevenPointMap d Q =
      orderSevenPointMap d Q := hmap8.symm.trans hinvariant
  have h7image : (7 : ℕ) • orderSevenPointMap d Q = 0 := by
    calc
      (7 : ℕ) • orderSevenPointMap d Q =
          (8 : ℕ) • orderSevenPointMap d Q -
            orderSevenPointMap d Q := by abel
      _ = 0 := by rw [h8image]; simp
  rw [hkernel]
  exact h7image.symm

theorem addOrderOf_orderSevenPointMap_of_order_fortyNine_of_kernel
    {d : ℚ} [(orderSevenFamily d).IsElliptic]
    {Q : (orderSevenFamily d).toAffine.Point}
    (hQ : addOrderOf Q = 49)
    (hkernel : orderSevenPointMap d ((7 : ℕ) • Q) = 0) :
    addOrderOf (orderSevenPointMap d Q) = 7 := by
  exact addOrderOf_orderSevenPointMap_of_order_fortyNine hQ hkernel
    (orderSevenPointMap_seven_nsmul_of_order_fortyNine hQ hkernel)

theorem exists_orderSevenHauptmodul_of_order_fortyNine_image_of_kernel
    {d : ℚ} [(orderSevenFamily d).IsElliptic]
    {Q : (orderSevenFamily d).toAffine.Point}
    (hQ : addOrderOf Q = 49)
    (hkernel : orderSevenPointMap d ((7 : ℕ) • Q) = 0) :
    ∃ B : ℚ, B ≠ 0 ∧
      orderSevenJNumerator B * (orderSevenQuotient d).Δ =
        (orderSevenQuotient d).c₄ ^ 3 * B ^ 7 := by
  exact exists_orderSevenHauptmodul_of_order_fortyNine_image hQ hkernel
    (orderSevenPointMap_seven_nsmul_of_order_fortyNine hQ hkernel)

theorem orderSevenResidualHauptmodul_spec_of_order_fortyNine_of_kernel
    {d x y : ℚ} [(orderSevenFamily d).IsElliptic]
    (hP : (orderSevenFamily d).toAffine.Nonsingular x y)
    (hQ : addOrderOf
      (WeierstrassCurve.Affine.Point.some x y hP :
        (orderSevenFamily d).toAffine.Point) = 49)
    (hkernel : orderSevenPointMap d
      ((7 : ℕ) • WeierstrassCurve.Affine.Point.some x y hP) = 0) :
    orderSevenResidualHauptmodul d x y ≠ 0 ∧
      orderSevenJNumerator (orderSevenResidualHauptmodul d x y) *
          (orderSevenQuotient d).Δ =
        (orderSevenQuotient d).c₄ ^ 3 *
          orderSevenResidualHauptmodul d x y ^ 7 := by
  exact orderSevenResidualHauptmodul_spec_of_order_fortyNine
    hP hQ hkernel
      (orderSevenPointMap_seven_nsmul_of_order_fortyNine hQ hkernel)

theorem orderSevenG7F_residual_eq_zero_of_order_fortyNine_of_kernel
    {d x y : ℚ} [(orderSevenFamily d).IsElliptic]
    (hP : (orderSevenFamily d).toAffine.Nonsingular x y)
    (hQ : addOrderOf
      (WeierstrassCurve.Affine.Point.some x y hP :
        (orderSevenFamily d).toAffine.Point) = 49)
    (hkernel : orderSevenPointMap d
      ((7 : ℕ) • WeierstrassCurve.Affine.Point.some x y hP) = 0)
    (hoff : orderSevenFrickeParameter d ≠
      orderSevenResidualHauptmodul d x y) :
    orderSevenG7F (orderSevenFrickeParameter d)
        (orderSevenResidualHauptmodul d x y) = 0 := by
  exact orderSevenG7F_residual_eq_zero_of_order_fortyNine
    hP hQ hkernel
      (orderSevenPointMap_seven_nsmul_of_order_fortyNine hQ hkernel) hoff

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NDouble === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D57 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionPrincipalSmallPrimes.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module NumberField

namespace MazurTorsion.XOneEighteenTwoDivisionPrincipalSmallPrimes

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumber
open MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant
open MazurTorsion.XOneEighteenTwoDivisionIntegralModel
open MazurTorsion.XOneEighteenTwoDivisionIntegralElements
open MazurTorsion.XOneEighteenTwoDivisionSmallPrimes
open NumberField Ideal RingOfIntegers UniqueFactorizationMonoid

def dyadicQuotientInversePolynomialInt : Polynomial ℤ :=
  4 * X ^ 8 - 14 * X ^ 7 + 7 * X ^ 6 + 25 * X ^ 5 -
    26 * X ^ 4 - 22 * X ^ 3 + 24 * X ^ 2 + 10 * X - 5

private def dyadicQuotientBezoutPolynomialInt : Polynomial ℤ :=
  -8 * X ^ 7 + 28 * X ^ 6 - 22 * X ^ 5 - 26 * X ^ 4 +
    44 * X ^ 3 + 7 * X ^ 2 - 15 * X + 6

private theorem dyadicQuotient_bezout_identity :
    dyadicQuotientPolynomialInt * dyadicQuotientInversePolynomialInt =
      1 + dyadicQuotientBezoutPolynomialInt * normalizedPolynomialInt := by
  simp only [dyadicQuotientPolynomialInt,
    dyadicQuotientInversePolynomialInt,
    dyadicQuotientBezoutPolynomialInt, normalizedPolynomialInt]
  ring

def dyadicQuotientInverseInteger : NumberField.RingOfIntegers M :=
  Polynomial.aeval normalizedInteger dyadicQuotientInversePolynomialInt

private theorem dyadicQuotientInteger_eq_aeval :
    dyadicQuotientInteger =
      Polynomial.aeval normalizedInteger dyadicQuotientPolynomialInt := by
  apply RingOfIntegers.coe_injective
  change (dyadicQuotientInteger : M) =
    (IsScalarTower.toAlgHom ℤ (NumberField.RingOfIntegers M) M)
      (Polynomial.aeval normalizedInteger dyadicQuotientPolynomialInt)
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ (NumberField.RingOfIntegers M) M)
      normalizedInteger dyadicQuotientPolynomialInt]
  simpa only [dyadicQuotientInteger_coe, normalizedInteger_coe,
    IsScalarTower.toAlgHom_apply] using beta_sq_mul_alpha_div_two_formula

theorem dyadicQuotientInteger_mul_inverse :
    dyadicQuotientInteger * dyadicQuotientInverseInteger = 1 := by
  rw [dyadicQuotientInteger_eq_aeval, dyadicQuotientInverseInteger,
    ← map_mul, dyadicQuotient_bezout_identity]
  simp only [map_add, map_one, map_mul, normalizedInteger_aeval,
    mul_zero, add_zero]

theorem dyadicQuotientInteger_isUnit : IsUnit dyadicQuotientInteger := by
  exact ⟨⟨dyadicQuotientInteger, dyadicQuotientInverseInteger,
    dyadicQuotientInteger_mul_inverse,
    by rw [mul_comm, dyadicQuotientInteger_mul_inverse]⟩, rfl⟩

def triadicQuotientInversePolynomialInt : Polynomial ℤ :=
  X ^ 8 - 4 * X ^ 7 + 4 * X ^ 6 + 3 * X ^ 5 -
    7 * X ^ 4 - X ^ 3 + 5 * X ^ 2 - 1

private def triadicQuotientBezoutPolynomialInt : Polynomial ℤ :=
  -3 * X ^ 7 + 13 * X ^ 6 - 16 * X ^ 5 - 5 * X ^ 4 +
    25 * X ^ 3 - 8 * X ^ 2 - 11 * X + 4

private theorem triadicQuotient_bezout_identity :
    triadicQuotientPolynomialInt * triadicQuotientInversePolynomialInt =
      1 + triadicQuotientBezoutPolynomialInt * normalizedPolynomialInt := by
  simp only [triadicQuotientPolynomialInt,
    triadicQuotientInversePolynomialInt,
    triadicQuotientBezoutPolynomialInt, normalizedPolynomialInt]
  ring

def triadicQuotientInverseInteger : NumberField.RingOfIntegers M :=
  Polynomial.aeval normalizedInteger triadicQuotientInversePolynomialInt

private theorem triadicQuotientInteger_eq_aeval :
    triadicQuotientInteger =
      Polynomial.aeval normalizedInteger triadicQuotientPolynomialInt := by
  apply RingOfIntegers.coe_injective
  change (triadicQuotientInteger : M) =
    (IsScalarTower.toAlgHom ℤ (NumberField.RingOfIntegers M) M)
      (Polynomial.aeval normalizedInteger triadicQuotientPolynomialInt)
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ (NumberField.RingOfIntegers M) M)
      normalizedInteger triadicQuotientPolynomialInt]
  simpa only [triadicQuotientInteger_coe, normalizedInteger_coe,
    IsScalarTower.toAlgHom_apply] using rho_cube_div_three_formula

theorem triadicQuotientInteger_mul_inverse :
    triadicQuotientInteger * triadicQuotientInverseInteger = 1 := by
  rw [triadicQuotientInteger_eq_aeval, triadicQuotientInverseInteger,
    ← map_mul, triadicQuotient_bezout_identity]
  simp only [map_add, map_one, map_mul, normalizedInteger_aeval,
    mul_zero, add_zero]

theorem triadicQuotientInteger_isUnit : IsUnit triadicQuotientInteger := by
  exact ⟨⟨triadicQuotientInteger, triadicQuotientInverseInteger,
    triadicQuotientInteger_mul_inverse,
    by rw [mul_comm, triadicQuotientInteger_mul_inverse]⟩, rfl⟩

private theorem dyadic_element_factorization :
    betaInteger ^ 2 * alphaInteger =
      dyadicQuotientInteger * (2 : NumberField.RingOfIntegers M) := by
  apply RingOfIntegers.coe_injective
  simp only [map_mul, map_pow, betaInteger_coe, alphaInteger_coe,
    dyadicQuotientInteger_coe, map_ofNat]
  field_simp

theorem span_two_eq_span_alpha_mul_span_beta_sq :
    Ideal.span {(2 : NumberField.RingOfIntegers M)} =
      Ideal.span {alphaInteger} * Ideal.span {betaInteger} ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
    mul_comm alphaInteger (betaInteger ^ 2), dyadic_element_factorization]
  exact (Ideal.span_singleton_mul_left_unit dyadicQuotientInteger_isUnit 2).symm

private theorem triadic_element_factorization :
    rhoInteger ^ 3 =
      triadicQuotientInteger * (3 : NumberField.RingOfIntegers M) := by
  apply RingOfIntegers.coe_injective
  simp only [map_pow, rhoInteger_coe, triadicQuotientInteger_coe, map_mul,
    map_ofNat]
  field_simp

theorem span_three_eq_span_rho_cube :
    Ideal.span {(3 : NumberField.RingOfIntegers M)} =
      Ideal.span {rhoInteger} ^ 3 := by
  rw [Ideal.span_singleton_pow, triadic_element_factorization]
  exact (Ideal.span_singleton_mul_left_unit triadicQuotientInteger_isUnit 3).symm

private theorem coefficientField_finrank : Module.finrank ℚ Q.K = 3 := by
  rw [coefficientPowerBasis.finrank, coefficientPowerBasis_dim]

private theorem absolute_norm_alpha : Algebra.norm ℚ alpha = 8 := by
  rw [← Algebra.norm_norm (R := ℚ) (S := Q.K), norm_alpha]
  change Algebra.norm ℚ (algebraMap ℚ Q.K 2) = 8
  rw [Algebra.norm_algebraMap, coefficientField_finrank]
  norm_num

private theorem integer_norm_alphaInteger :
    Algebra.norm ℤ alphaInteger = 8 := by
  apply Rat.intCast_inj.mp
  rw [Algebra.coe_norm_int]
  simpa only [alphaInteger_coe, Int.cast_ofNat] using absolute_norm_alpha

theorem absNorm_span_alpha :
    Ideal.absNorm (Ideal.span {alphaInteger}) = 8 := by
  rw [Ideal.absNorm_span_singleton, integer_norm_alphaInteger]
  norm_num

theorem absNorm_span_beta :
    Ideal.absNorm (Ideal.span {betaInteger}) = 8 := by
  have htwo : Ideal.absNorm
      (Ideal.span {(2 : NumberField.RingOfIntegers M)}) = 512 := by
    calc
      Ideal.absNorm
          (Ideal.span {(2 : NumberField.RingOfIntegers M)}) =
        2 ^ Module.finrank ℤ (NumberField.RingOfIntegers M) := by
          simpa using
            (Ideal.absNorm_span_natCast
              (S := NumberField.RingOfIntegers M) 2)
      _ = 512 := by
        rw [RingOfIntegers.rank, finrank_M_over_rat]
        norm_num
  have h := congrArg Ideal.absNorm span_two_eq_span_alpha_mul_span_beta_sq
  rw [htwo, map_mul, map_pow, absNorm_span_alpha] at h
  have hpow : Ideal.absNorm (Ideal.span {betaInteger}) ^ 2 = 8 ^ 2 := by
    norm_num at h ⊢
    omega
  exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hpow

theorem absNorm_span_rho :
    Ideal.absNorm (Ideal.span {rhoInteger}) = 27 := by
  have hthree : Ideal.absNorm
      (Ideal.span {(3 : NumberField.RingOfIntegers M)}) = 19683 := by
    calc
      Ideal.absNorm
          (Ideal.span {(3 : NumberField.RingOfIntegers M)}) =
        3 ^ Module.finrank ℤ (NumberField.RingOfIntegers M) := by
          simpa using
            (Ideal.absNorm_span_natCast
              (S := NumberField.RingOfIntegers M) 3)
      _ = 19683 := by
        rw [RingOfIntegers.rank, finrank_M_over_rat]
        norm_num
  have h := congrArg Ideal.absNorm span_three_eq_span_rho_cube
  rw [hthree, map_pow] at h
  have hpow : Ideal.absNorm (Ideal.span {rhoInteger}) ^ 3 = 27 ^ 3 := by
    norm_num at h ⊢
    exact h.symm
  exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) hpow

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

theorem coefficientPolynomialMod_two_irreducible :
    Irreducible (coefficientPolynomialMod 2) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdegree : (coefficientPolynomialMod 2).natDegree = 3 := by
      simp only [coefficientPolynomialMod]
      compute_degree!
    rw [hdegree]
    norm_num
  · intro z
    unfold Polynomial.IsRoot
    simp only [coefficientPolynomialMod, eval_sub, eval_pow, eval_X,
      eval_mul, eval_ofNat, eval_one]
    fin_cases z <;> decide

private theorem coefficient_exponent_not_dvd_two :
    ¬ 2 ∣ NumberField.RingOfIntegers.exponent coefficientInteger := by
  rw [RingOfIntegers.not_dvd_exponent_iff]
  have hspan : Ideal.span {(81 : ℤ)} ≤
      Ideal.comap (algebraMap ℤ (NumberField.RingOfIntegers Q.K))
        (conductor ℤ coefficientInteger) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact coefficient_discriminant_mem_conductor
  exact ((Ideal.isCoprime_span_singleton_iff (81 : ℤ) (2 : ℤ)).mpr
    (by norm_num)).codisjoint.mono_left hspan

theorem coefficient_inertiaDeg_eq_three_at_two
    (P : Ideal (NumberField.RingOfIntegers Q.K))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)})
      (NumberField.RingOfIntegers Q.K)) :
    P.inertiaDeg ℤ = 3 := by
  have hirr : Irreducible
      ((minpoly ℤ coefficientInteger).map (Int.castRingHom (ZMod 2))) := by
    rw [coefficientInteger_minpoly, coefficientPolynomialInt_map_zmod]
    exact coefficientPolynomialMod_two_irreducible
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    coefficient_exponent_not_dvd_two
  have hfactor := (e ⟨P, hP⟩).2
  have hdegree :=
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      coefficient_exponent_not_dvd_two hfactor
  simp only [Subtype.coe_eta] at hdegree
  change (e ⟨P, hP⟩ : Polynomial (ZMod 2)) ∈
      (normalizedFactors
        ((minpoly ℤ coefficientInteger).map
          (Int.castRingHom (ZMod 2)))).toFinset at hfactor
  rw [normalizedFactors_irreducible hirr,
    (minpoly.monic coefficientInteger.isIntegral).map
      (Int.castRingHom (ZMod 2)) |>.normalize_eq_self] at hfactor
  simp only [Multiset.toFinset_singleton, Finset.mem_singleton] at hfactor
  rw [hfactor] at hdegree
  have heq := e.symm_apply_apply ⟨P, hP⟩
  have hideal : ((e.symm (e ⟨P, hP⟩)).1 :
      Ideal (NumberField.RingOfIntegers Q.K)) = P :=
    congrArg Subtype.val heq
  rw [hideal] at hdegree
  rw [coefficientInteger_minpoly, coefficientPolynomialInt_map_zmod] at hdegree
  have hnatDegree : (coefficientPolynomialMod 2).natDegree = 3 := by
    simp only [coefficientPolynomialMod]
    compute_degree!
  exact hdegree.trans hnatDegree

theorem compositum_inertiaDeg_ge_three_at_two
    (P : Ideal (NumberField.RingOfIntegers M))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)})
      (NumberField.RingOfIntegers M)) :
    3 ≤ P.inertiaDeg ℤ := by
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(2 : ℤ)}) := hP.2
  let QP : Ideal (NumberField.RingOfIntegers Q.K) :=
    P.under (NumberField.RingOfIntegers Q.K)
  have hQP : QP ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)})
      (NumberField.RingOfIntegers Q.K) := ⟨inferInstance, inferInstance⟩
  have hdegree : QP.inertiaDeg ℤ = 3 :=
    coefficient_inertiaDeg_eq_three_at_two QP hQP
  have htower := Ideal.inertiaDeg_tower (R := ℤ) QP P
  rw [hdegree] at htower
  exact Nat.le_of_dvd (P.inertiaDeg_pos ℤ)
    ⟨P.inertiaDeg (NumberField.RingOfIntegers Q.K), htower⟩

theorem eight_le_absNorm_of_mem_primesOver_two
    (P : Ideal (NumberField.RingOfIntegers M))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)})
      (NumberField.RingOfIntegers M)) :
    8 ≤ P.absNorm := by
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(2 : ℤ)}) := hP.2
  rw [← Ideal.pow_inertiaDeg 2 P]
  exact pow_le_pow_right' (by norm_num : 1 ≤ (2 : ℕ))
    (compositum_inertiaDeg_ge_three_at_two P hP)

private theorem eq_of_dvd_of_eight_le_absNorm
    {P I : Ideal (NumberField.RingOfIntegers M)}
    (hdiv : P ∣ I) (hP : 8 ≤ P.absNorm) (hI : I.absNorm = 8) :
    P = I := by
  have hle : I ≤ P := Ideal.dvd_iff_le.mp hdiv
  have hnormDvd : P.absNorm ∣ I.absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  have hPupper : P.absNorm ≤ 8 := by
    rw [← hI]
    exact Nat.le_of_dvd (hI.symm ▸ by norm_num) hnormDvd
  have hPnorm : P.absNorm = 8 := le_antisymm hPupper hP
  obtain ⟨J, hJ⟩ := hdiv
  have hnorm := congrArg Ideal.absNorm hJ
  rw [map_mul, hPnorm, hI] at hnorm
  have hJnorm : J.absNorm = 1 := by omega
  have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJnorm
  rw [hJtop, mul_top] at hJ
  exact hJ.symm

theorem prime_over_two_eq_span_alpha_or_beta
    (P : Ideal (NumberField.RingOfIntegers M))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)})
      (NumberField.RingOfIntegers M)) :
    P = Ideal.span {alphaInteger} ∨ P = Ideal.span {betaInteger} := by
  have hprime : Prime P :=
    Ideal.prime_of_mem_primesOver (by norm_num) hP
  letI : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 2
  have hPtwo : P ∣ Ideal.span
      {(2 : NumberField.RingOfIntegers M)} := by
    have hmap :=
      (Ideal.liesOver_iff_dvd_map hP.1.ne_top).mp hP.2
    simpa only [Ideal.map_span, Set.image_singleton, map_ofNat] using hmap
  have hprod : P ∣
      Ideal.span {alphaInteger} * Ideal.span {betaInteger} ^ 2 := by
    rw [← span_two_eq_span_alpha_mul_span_beta_sq]
    exact hPtwo
  have hlower := eight_le_absNorm_of_mem_primesOver_two P hP
  rcases hprime.dvd_or_dvd hprod with hAlpha | hBetaSq
  · exact Or.inl
      (eq_of_dvd_of_eight_le_absNorm hAlpha hlower absNorm_span_alpha)
  · have hBeta : P ∣ Ideal.span {betaInteger} :=
      hprime.dvd_of_dvd_pow hBetaSq
    exact Or.inr
      (eq_of_dvd_of_eight_le_absNorm hBeta hlower absNorm_span_beta)

end

end MazurTorsion.XOneEighteenTwoDivisionPrincipalSmallPrimes
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D57 === -/
