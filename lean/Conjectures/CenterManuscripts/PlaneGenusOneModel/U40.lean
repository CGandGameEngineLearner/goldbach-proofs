import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalTwoTwelve
import Conjectures.CenterManuscripts.MazurCompositeExclusions.LowTorsionObstructions
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ThreeTorsion
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U33
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U35
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U36
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U38
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U39

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB11.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NDerivative === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingDerivative.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenDoublingDerivative

def veluXHomogeneous
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ u v : ℚ) : ℚ :=
  u ^ 7 + a₆ * u ^ 6 * v + a₅ * u ^ 5 * v ^ 2 +
    a₄ * u ^ 4 * v ^ 3 + a₃ * u ^ 3 * v ^ 4 +
    a₂ * u ^ 2 * v ^ 5 + a₁ * u * v ^ 6 + a₀ * v ^ 7

def veluXHomogeneousDirectional
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ u v du dv : ℚ) : ℚ :=
  (7 * u ^ 6 + 6 * a₆ * u ^ 5 * v + 5 * a₅ * u ^ 4 * v ^ 2 +
      4 * a₄ * u ^ 3 * v ^ 3 + 3 * a₃ * u ^ 2 * v ^ 4 +
      2 * a₂ * u * v ^ 5 + a₁ * v ^ 6) * du +
    (a₆ * u ^ 6 + 2 * a₅ * u ^ 5 * v + 3 * a₄ * u ^ 4 * v ^ 2 +
      4 * a₃ * u ^ 3 * v ^ 3 + 5 * a₂ * u ^ 2 * v ^ 4 +
      6 * a₁ * u * v ^ 5 + 7 * a₀ * v ^ 6) * dv

def kernelHomogeneous (b c u v : ℚ) : ℚ :=
  u * (u - b * v) * (u - c * v)

def kernelHomogeneousDirectional (b c u v du dv : ℚ) : ℚ :=
  ((u - b * v) * (u - c * v) + u * (u - c * v) +
      u * (u - b * v)) * du +
    (-b * u * (u - c * v) - c * u * (u - b * v)) * dv

def veluDifferentialHomogeneous
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c u v : ℚ) : ℚ :=
  (7 * u ^ 6 + 6 * a₆ * u ^ 5 * v + 5 * a₅ * u ^ 4 * v ^ 2 +
      4 * a₄ * u ^ 3 * v ^ 3 + 3 * a₃ * u ^ 2 * v ^ 4 +
      2 * a₂ * u * v ^ 5 + a₁ * v ^ 6) *
      kernelHomogeneous b c u v -
    2 * veluXHomogeneous a₆ a₅ a₄ a₃ a₂ a₁ a₀ u v *
      ((u - b * v) * (u - c * v) + u * (u - c * v) +
        u * (u - b * v))

theorem veluXHomogeneous_directional
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c u v du dv : ℚ) :
    veluXHomogeneousDirectional a₆ a₅ a₄ a₃ a₂ a₁ a₀
          u v du dv * v * kernelHomogeneous b c u v -
        veluXHomogeneous a₆ a₅ a₄ a₃ a₂ a₁ a₀ u v *
          (dv * kernelHomogeneous b c u v +
            2 * v * kernelHomogeneousDirectional b c u v du dv) =
      veluDifferentialHomogeneous a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c u v *
        (du * v - u * dv) := by
  simp only [veluXHomogeneousDirectional, kernelHomogeneous,
    veluXHomogeneous, kernelHomogeneousDirectional,
    veluDifferentialHomogeneous]
  ring

noncomputable def completedCubicPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) : ℚ[X] :=
  C 4 * u ^ 3 + C W.b₂ * u ^ 2 * v + C (2 * W.b₄) * u * v ^ 2 +
    C W.b₆ * v ^ 3

noncomputable def doubleXPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) : ℚ[X] :=
  u ^ 4 - C W.b₄ * u ^ 2 * v ^ 2 - C (2 * W.b₆) * u * v ^ 3 -
    C W.b₈ * v ^ 4

noncomputable def doubleCompletedYPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) : ℚ[X] :=
  C 2 * u ^ 6 + C W.b₂ * u ^ 5 * v + C (5 * W.b₄) * u ^ 4 * v ^ 2 +
    C (10 * W.b₆) * u ^ 3 * v ^ 3 + C (10 * W.b₈) * u ^ 2 * v ^ 4 +
    C (W.b₂ * W.b₈ - W.b₄ * W.b₆) * u * v ^ 5 +
    C (W.b₄ * W.b₈ - W.b₆ ^ 2) * v ^ 6

noncomputable def veluXPolynomial
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ) (u v : ℚ[X]) : ℚ[X] :=
  u ^ 7 + C a₆ * u ^ 6 * v + C a₅ * u ^ 5 * v ^ 2 +
    C a₄ * u ^ 4 * v ^ 3 + C a₃ * u ^ 3 * v ^ 4 +
    C a₂ * u ^ 2 * v ^ 5 + C a₁ * u * v ^ 6 + C a₀ * v ^ 7

noncomputable def kernelPolynomial
    (b c : ℚ) (u v : ℚ[X]) : ℚ[X] :=
  u * (u - C b * v) * (u - C c * v)

noncomputable def veluDifferentialPolynomial
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c : ℚ)
    (u v : ℚ[X]) : ℚ[X] :=
  (C 7 * u ^ 6 + C (6 * a₆) * u ^ 5 * v + C (5 * a₅) * u ^ 4 * v ^ 2 +
      C (4 * a₄) * u ^ 3 * v ^ 3 + C (3 * a₃) * u ^ 2 * v ^ 4 +
      C (2 * a₂) * u * v ^ 5 + C a₁ * v ^ 6) *
      kernelPolynomial b c u v -
    C 2 * veluXPolynomial a₆ a₅ a₄ a₃ a₂ a₁ a₀ u v *
      ((u - C b * v) * (u - C c * v) +
        u * (u - C c * v) + u * (u - C b * v))

theorem eval_completedCubicPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) (x : ℚ) :
    (completedCubicPolynomial W u v).eval x =
      Doubling.completedCubicHomogeneous W (u.eval x) (v.eval x) := by
  simp [completedCubicPolynomial, Doubling.completedCubicHomogeneous]

theorem eval_derivative_completedCubicPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) (x : ℚ) :
    (derivative (completedCubicPolynomial W u v)).eval x =
      Doubling.completedCubicHomogeneousDirectional W
        (u.eval x) (v.eval x) ((derivative u).eval x)
          ((derivative v).eval x) := by
  simp [completedCubicPolynomial,
    Doubling.completedCubicHomogeneousDirectional, derivative_mul,
    derivative_pow]
  ring

theorem eval_doubleXPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) (x : ℚ) :
    (doubleXPolynomial W u v).eval x =
      Doubling.xNumeratorHomogeneous W (u.eval x) (v.eval x) := by
  simp [doubleXPolynomial, Doubling.xNumeratorHomogeneous]

theorem eval_derivative_doubleXPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) (x : ℚ) :
    (derivative (doubleXPolynomial W u v)).eval x =
      Doubling.xNumeratorHomogeneousDirectional W
        (u.eval x) (v.eval x) ((derivative u).eval x)
          ((derivative v).eval x) := by
  simp [doubleXPolynomial, Doubling.xNumeratorHomogeneousDirectional,
    derivative_sub, derivative_mul, derivative_pow]
  ring

theorem eval_doubleCompletedYPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) (x : ℚ) :
    (doubleCompletedYPolynomial W u v).eval x =
      Doubling.completedYNumeratorHomogeneous W (u.eval x) (v.eval x) := by
  simp [doubleCompletedYPolynomial,
    Doubling.completedYNumeratorHomogeneous]

theorem eval_veluXPolynomial
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ) (u v : ℚ[X]) (x : ℚ) :
    (veluXPolynomial a₆ a₅ a₄ a₃ a₂ a₁ a₀ u v).eval x =
      veluXHomogeneous a₆ a₅ a₄ a₃ a₂ a₁ a₀ (u.eval x) (v.eval x) := by
  simp [veluXPolynomial, veluXHomogeneous]

theorem eval_derivative_veluXPolynomial
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ) (u v : ℚ[X]) (x : ℚ) :
    (derivative (veluXPolynomial a₆ a₅ a₄ a₃ a₂ a₁ a₀ u v)).eval x =
      veluXHomogeneousDirectional a₆ a₅ a₄ a₃ a₂ a₁ a₀
        (u.eval x) (v.eval x) ((derivative u).eval x)
          ((derivative v).eval x) := by
  simp [veluXPolynomial, veluXHomogeneousDirectional, derivative_mul,
    derivative_pow]
  ring

theorem eval_kernelPolynomial
    (b c : ℚ) (u v : ℚ[X]) (x : ℚ) :
    (kernelPolynomial b c u v).eval x =
      kernelHomogeneous b c (u.eval x) (v.eval x) := by
  simp [kernelPolynomial, kernelHomogeneous]

theorem eval_derivative_kernelPolynomial
    (b c : ℚ) (u v : ℚ[X]) (x : ℚ) :
    (derivative (kernelPolynomial b c u v)).eval x =
      kernelHomogeneousDirectional b c (u.eval x) (v.eval x)
        ((derivative u).eval x) ((derivative v).eval x) := by
  simp [kernelPolynomial, kernelHomogeneousDirectional, derivative_sub,
    derivative_mul]
  ring

theorem eval_veluDifferentialPolynomial
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c : ℚ)
    (u v : ℚ[X]) (x : ℚ) :
    (veluDifferentialPolynomial a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c u v).eval x =
      veluDifferentialHomogeneous a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c
        (u.eval x) (v.eval x) := by
  simp [veluDifferentialPolynomial, veluDifferentialHomogeneous,
    kernelPolynomial, kernelHomogeneous, veluXPolynomial,
    veluXHomogeneous]

private theorem vertical_of_common_denominator_derivative
    {A Ad B Bd H Hd Kh Khd Q Qd Ht Htd Nh R Rt K N : ℚ}
    (hA : A = B) (hAd : Ad = Bd)
    (hden : H * Kh ^ 2 = Q * Ht)
    (hdendot : Hd * Kh ^ 2 + 2 * H * Kh * Khd = Qd * Ht + Q * Htd)
    (hleft : Ad * H * Kh - A * (Hd * Kh + 2 * H * Khd) = 2 * Nh * R)
    (hright : Bd * Q * Ht - B * (Qd * Ht + Q * Htd) = 2 * Rt * K * N)
    (hKh : Kh = K * N) (hK : K ≠ 0) (hN : N ≠ 0) :
    Nh * R = Rt := by
  have hcommon :
      Kh * (Ad * H * Kh - A * (Hd * Kh + 2 * H * Khd)) =
        Bd * Q * Ht - B * (Qd * Ht + Q * Htd) := by
    linear_combination
      Ad * hden + (Q * Ht) * hAd - A * hdendot -
        (Qd * Ht + Q * Htd) * hA
  rw [hleft, hright, hKh] at hcommon
  have hcancel : (2 * K * N) * (Nh * R) = (2 * K * N) * Rt := by
    linear_combination hcommon
  exact mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (by norm_num) hK) hN) hcancel

private theorem vertical_of_polynomial_certificates
    (A B H Kh K N Q Ht : ℚ[X]) (x Nh R Rt : ℚ)
    (hA : A = B) (hKh : Kh = K * N) (hQ : Q = K ^ 2)
    (hHt : Ht = H * N ^ 2)
    (hK : K.eval x ≠ 0) (hN : N.eval x ≠ 0)
    (hleft :
      (derivative A).eval x * H.eval x * Kh.eval x - A.eval x *
          ((derivative H).eval x * Kh.eval x +
            2 * H.eval x * (derivative Kh).eval x) =
        2 * Nh * R)
    (hright :
      (derivative B).eval x * Q.eval x * Ht.eval x - B.eval x *
          ((derivative Q).eval x * Ht.eval x +
            Q.eval x * (derivative Ht).eval x) =
        2 * Rt * K.eval x * N.eval x) :
    Nh * R = Rt := by
  have hdenPoly : H * Kh ^ 2 = Q * Ht := by
    rw [hKh, hQ, hHt]
    ring
  have hAeval : A.eval x = B.eval x := by rw [hA]
  have hAderiv : (derivative A).eval x = (derivative B).eval x := by rw [hA]
  have hden : H.eval x * Kh.eval x ^ 2 = Q.eval x * Ht.eval x := by
    simpa using congrArg (Polynomial.eval x) hdenPoly
  have hdendot :
      (derivative H).eval x * Kh.eval x ^ 2 +
          2 * H.eval x * Kh.eval x * (derivative Kh).eval x =
        (derivative Q).eval x * Ht.eval x +
          Q.eval x * (derivative Ht).eval x := by
    have hd := congrArg Polynomial.derivative hdenPoly
    have hde := congrArg (Polynomial.eval x) hd
    simp [derivative_mul, derivative_pow] at hde
    linear_combination hde
  have hKheval : Kh.eval x = K.eval x * N.eval x := by
    simpa using congrArg (Polynomial.eval x) hKh
  exact vertical_of_common_denominator_derivative
    hAeval hAderiv hden hdendot hleft hright hKheval hK hN

noncomputable def sourceCompletedCubic
    (W : WeierstrassCurve ℚ) : ℚ[X] :=
  completedCubicPolynomial W X 1

noncomputable def sourceDoubleX
    (W : WeierstrassCurve ℚ) : ℚ[X] :=
  doubleXPolynomial W X 1

noncomputable def sourceDoubleCompletedY
    (W : WeierstrassCurve ℚ) : ℚ[X] :=
  doubleCompletedYPolynomial W X 1

noncomputable def baseVeluX
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ) : ℚ[X] :=
  veluXPolynomial a₆ a₅ a₄ a₃ a₂ a₁ a₀ X 1

noncomputable def baseKernel (b c : ℚ) : ℚ[X] :=
  kernelPolynomial b c X 1

noncomputable def baseVeluDifferential
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c : ℚ) : ℚ[X] :=
  veluDifferentialPolynomial a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c X 1

noncomputable def composedVeluX
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ)
    (W : WeierstrassCurve ℚ) : ℚ[X] :=
  veluXPolynomial a₆ a₅ a₄ a₃ a₂ a₁ a₀
    (sourceDoubleX W) (sourceCompletedCubic W)

noncomputable def composedKernel
    (b c : ℚ) (W : WeierstrassCurve ℚ) : ℚ[X] :=
  kernelPolynomial b c (sourceDoubleX W) (sourceCompletedCubic W)

noncomputable def composedVeluDifferential
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c : ℚ)
    (W : WeierstrassCurve ℚ) : ℚ[X] :=
  veluDifferentialPolynomial a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c
    (sourceDoubleX W) (sourceCompletedCubic W)

noncomputable def targetDoubleX
    (W' : WeierstrassCurve ℚ)
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c : ℚ) : ℚ[X] :=
  doubleXPolynomial W'
    (baseVeluX a₆ a₅ a₄ a₃ a₂ a₁ a₀) (baseKernel b c ^ 2)

noncomputable def targetCompletedCubic
    (W' : WeierstrassCurve ℚ)
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c : ℚ) : ℚ[X] :=
  completedCubicPolynomial W'
    (baseVeluX a₆ a₅ a₄ a₃ a₂ a₁ a₀) (baseKernel b c ^ 2)

noncomputable def targetDoubleCompletedY
    (W' : WeierstrassCurve ℚ)
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c : ℚ) : ℚ[X] :=
  doubleCompletedYPolynomial W'
    (baseVeluX a₆ a₅ a₄ a₃ a₂ a₁ a₀) (baseKernel b c ^ 2)

theorem vertical_at_point
    (a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c : ℚ)
    (W W' : WeierstrassCurve ℚ) (x : ℚ)
    (hX : composedVeluX a₆ a₅ a₄ a₃ a₂ a₁ a₀ W =
      targetDoubleX W' a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c)
    (hkernel : composedKernel b c W =
      baseKernel b c * baseVeluDifferential a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c)
    (hlanding :
      targetCompletedCubic W' a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c =
        sourceCompletedCubic W *
          baseVeluDifferential a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c ^ 2)
    (hK : (baseKernel b c).eval x ≠ 0)
    (hN : (baseVeluDifferential a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c).eval x ≠ 0) :
    (composedVeluDifferential a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c W).eval x *
        (sourceDoubleCompletedY W).eval x =
      (targetDoubleCompletedY W' a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c).eval x := by
  let p := sourceDoubleX W
  let h := sourceCompletedCubic W
  let f := baseVeluX a₆ a₅ a₄ a₃ a₂ a₁ a₀
  let k := baseKernel b c
  let n := baseVeluDifferential a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c
  let q := k ^ 2
  let A := composedVeluX a₆ a₅ a₄ a₃ a₂ a₁ a₀ W
  let Kh := composedKernel b c W
  let Nh := composedVeluDifferential a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c W
  let B := targetDoubleX W' a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c
  let Ht := targetCompletedCubic W' a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c
  let Rs := sourceDoubleCompletedY W
  let Rt := targetDoubleCompletedY W' a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c
  have hsource :
      (derivative p).eval x * h.eval x - p.eval x * (derivative h).eval x =
        2 * Rs.eval x := by
    have hs := Doubling.xNumeratorHomogeneous_directional W x 1 1 0
    simp only [p, h, Rs, sourceDoubleX, sourceCompletedCubic,
      sourceDoubleCompletedY, eval_derivative_doubleXPolynomial,
      eval_doubleXPolynomial, eval_derivative_completedCubicPolynomial,
      eval_completedCubicPolynomial, eval_doubleCompletedYPolynomial,
      eval_X, eval_one, derivative_X, derivative_one]
    simpa using hs
  have hleft :
      (derivative A).eval x * h.eval x * Kh.eval x - A.eval x *
          ((derivative h).eval x * Kh.eval x +
            2 * h.eval x * (derivative Kh).eval x) =
        2 * Nh.eval x * Rs.eval x := by
    have hv := veluXHomogeneous_directional a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c
      (p.eval x) (h.eval x) ((derivative p).eval x) ((derivative h).eval x)
    have hv' :
        (derivative A).eval x * h.eval x * Kh.eval x - A.eval x *
            ((derivative h).eval x * Kh.eval x +
              2 * h.eval x * (derivative Kh).eval x) =
          Nh.eval x *
            ((derivative p).eval x * h.eval x -
              p.eval x * (derivative h).eval x) := by
      simpa only [A, Kh, Nh, p, h, composedVeluX, composedKernel,
        composedVeluDifferential, eval_derivative_veluXPolynomial,
        eval_veluXPolynomial, eval_derivative_kernelPolynomial,
        eval_kernelPolynomial, eval_veluDifferentialPolynomial] using hv
    rw [hv', hsource]
    ring
  have hbase :
      (derivative f).eval x * k.eval x -
          2 * f.eval x * (derivative k).eval x = n.eval x := by
    have hv := veluXHomogeneous_directional a₆ a₅ a₄ a₃ a₂ a₁ a₀ b c x 1 1 0
    simp only [f, k, n, baseVeluX, baseKernel, baseVeluDifferential,
      eval_derivative_veluXPolynomial, eval_veluXPolynomial,
      eval_derivative_kernelPolynomial, eval_kernelPolynomial,
      eval_veluDifferentialPolynomial, eval_X, eval_one, derivative_X,
      derivative_one, eval_zero, mul_one, mul_zero, zero_mul,
      sub_zero] at hv ⊢
    linear_combination hv
  have hcross :
      (derivative f).eval x * q.eval x - f.eval x * (derivative q).eval x =
        k.eval x * n.eval x := by
    simp [q, derivative_pow]
    linear_combination k.eval x * hbase
  have hright :
      (derivative B).eval x * q.eval x * Ht.eval x - B.eval x *
          ((derivative q).eval x * Ht.eval x +
            q.eval x * (derivative Ht).eval x) =
        2 * Rt.eval x * k.eval x * n.eval x := by
    have ht := Doubling.xNumeratorHomogeneous_directional W'
      (f.eval x) (q.eval x) ((derivative f).eval x) ((derivative q).eval x)
    have ht' :
        (derivative B).eval x * q.eval x * Ht.eval x - B.eval x *
            ((derivative q).eval x * Ht.eval x +
              q.eval x * (derivative Ht).eval x) =
          2 * Rt.eval x *
            ((derivative f).eval x * q.eval x -
              f.eval x * (derivative q).eval x) := by
      simpa only [B, Ht, Rt, f, q, targetDoubleX,
        targetCompletedCubic, targetDoubleCompletedY,
        eval_derivative_doubleXPolynomial, eval_doubleXPolynomial,
        eval_derivative_completedCubicPolynomial,
        eval_completedCubicPolynomial,
        eval_doubleCompletedYPolynomial] using ht
    rw [ht', hcross]
    ring
  apply vertical_of_polynomial_certificates A B h Kh k n q Ht x
    (Nh.eval x) (Rs.eval x) (Rt.eval x)
  · simpa only [A, B] using hX
  · simpa only [Kh, k, n] using hkernel
  · rfl
  · simpa only [Ht, h, n] using hlanding
  · simpa only [k] using hK
  · simpa only [n] using hN
  · exact hleft
  · exact hright

end MazurTorsion.Kubert.OrderSevenDoublingDerivative

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingSpecialization.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenDoublingSpecialization

open OrderSevenDoublingDerivative

def a₆ (d : ℚ) : ℚ := -2 * d * (d - 1) * (d + 1)

def a₅ (d : ℚ) : ℚ :=
  d * (d - 1) *
    (d ^ 5 + 2 * d ^ 4 - 3 * d ^ 3 + 5 * d ^ 2 - 7 * d + 1)

def a₄ (d : ℚ) : ℚ :=
  -d ^ 3 * (d - 1) ^ 2 *
    (6 * d ^ 4 - 9 * d ^ 3 + 12 * d ^ 2 - 13 * d - 1)

def a₃ (d : ℚ) : ℚ :=
  d ^ 4 * (d - 1) ^ 3 *
    (d ^ 5 + d ^ 4 + 4 * d ^ 3 - 8 * d ^ 2 - 7 * d - 1)

def a₂ (d : ℚ) : ℚ :=
  -d ^ 6 * (d - 1) ^ 4 * (d + 1) * (3 * d ^ 2 - 5 * d - 3)

def a₁ (d : ℚ) : ℚ :=
  d ^ 8 * (d - 1) ^ 5 * (d ^ 2 - 3 * d - 3)

def a₀ (d : ℚ) : ℚ := d ^ 10 * (d - 1) ^ 6

noncomputable def differentialPolynomial (d : ℚ) : ℚ[X] :=
  X ^ 9 - C (3 * d * (d - 1) * (d + 1)) * X ^ 8 -
    C (d * (d - 1) *
      (d ^ 5 - 2 * d ^ 4 - 12 * d ^ 3 + 14 * d ^ 2 - 3 * d + 1)) * X ^ 7 -
    C (d ^ 2 * (d - 1) ^ 2 *
      (d ^ 6 - 9 * d ^ 5 + 25 * d ^ 4 - 22 * d ^ 3 +
        16 * d ^ 2 - 4 * d + 1)) * X ^ 6 +
    C (3 * d ^ 4 * (d - 1) ^ 3 *
      (d ^ 4 - 7 * d ^ 3 + 13 * d ^ 2 + 2)) * X ^ 5 +
    C (d ^ 5 * (d - 1) ^ 4 *
      (d ^ 6 - 10 * d ^ 5 + 35 * d ^ 4 - 36 * d ^ 3 -
        21 * d ^ 2 - 18 * d - 1)) * X ^ 4 +
    C (d ^ 7 * (d - 1) ^ 5 *
      (d ^ 5 - 5 * d ^ 4 - 3 * d ^ 3 + 27 * d ^ 2 + 30 * d + 5)) * X ^ 3 +
    C (3 * d ^ 9 * (d - 1) ^ 6 *
      (d ^ 3 - 2 * d ^ 2 - 8 * d - 3)) * X ^ 2 -
    C (d ^ 11 * (d - 1) ^ 7 * (d ^ 2 - 7 * d - 7)) * X -
    C (2 * d ^ 13 * (d - 1) ^ 8)

@[simp] theorem differentialPolynomial_eval (d x : ℚ) :
    (differentialPolynomial d).eval x =
      orderSevenVeluDifferentialNumerator d x := by
  simp [differentialPolynomial,
    orderSevenVeluDifferentialNumerator]

theorem baseVeluDifferential_eq (d : ℚ) :
    baseVeluDifferential (a₆ d) (a₅ d) (a₄ d) (a₃ d)
        (a₂ d) (a₁ d) (a₀ d) (orderSevenB d) (orderSevenC d) =
      differentialPolynomial d := by
  apply Polynomial.funext
  intro x
  simp [baseVeluDifferential, veluDifferentialPolynomial,
    veluXPolynomial, kernelPolynomial, a₆, a₅, a₄, a₃, a₂, a₁, a₀,
    differentialPolynomial, orderSevenB, orderSevenC]
  ring

theorem kernel_polynomial_identity (d : ℚ) :
    composedKernel (orderSevenB d) (orderSevenC d) (orderSevenFamily d) =
      baseKernel (orderSevenB d) (orderSevenC d) *
        baseVeluDifferential (a₆ d) (a₅ d) (a₄ d) (a₃ d)
          (a₂ d) (a₁ d) (a₀ d) (orderSevenB d) (orderSevenC d) := by
  rw [baseVeluDifferential_eq]
  apply Polynomial.funext
  intro x
  simp [composedKernel, sourceDoubleX, sourceCompletedCubic,
    doubleXPolynomial, completedCubicPolynomial, baseKernel,
    kernelPolynomial, differentialPolynomial, orderSevenFamily,
    orderSevenB, orderSevenC, tateNormalCurve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem landing_polynomial_identity (d : ℚ) :
    targetCompletedCubic (orderSevenQuotient d)
        (a₆ d) (a₅ d) (a₄ d) (a₃ d) (a₂ d) (a₁ d) (a₀ d)
        (orderSevenB d) (orderSevenC d) =
      sourceCompletedCubic (orderSevenFamily d) *
        baseVeluDifferential (a₆ d) (a₅ d) (a₄ d) (a₃ d)
          (a₂ d) (a₁ d) (a₀ d) (orderSevenB d) (orderSevenC d) ^ 2 := by
  rw [baseVeluDifferential_eq]
  apply Polynomial.funext
  intro x
  simp [targetCompletedCubic, sourceCompletedCubic,
    completedCubicPolynomial, baseVeluX, veluXPolynomial, baseKernel,
    kernelPolynomial, differentialPolynomial, a₆, a₅, a₄, a₃, a₂, a₁, a₀,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

end MazurTorsion.Kubert.OrderSevenDoublingSpecialization
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NDerivative === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X39 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveThreeIsogeny.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.OrderThirtyFive

open WeierstrassCurve.Affine
  IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum
open MazurTorsion.IntegerPrimeSpecialization

def veluThreeCandidateTarget : WeierstrassCurve ℚ :=
  ⟨4, 0, 7, -140, -791⟩

def veluThreeCandidateTargetIntegral : WeierstrassCurve ℤ :=
  ⟨4, 0, 7, -140, -791⟩

theorem veluThreeCandidateTargetIntegral_discriminant :
    veluThreeCandidateTargetIntegral.Δ = -13671875 := by
  norm_num [veluThreeCandidateTargetIntegral,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem map_veluThreeCandidateTargetIntegral :
    (veluThreeCandidateTargetIntegral.map
      (algebraMap ℤ ℚ)).toAffine =
        veluThreeCandidateTarget.toAffine := by
  ext <;> simp [veluThreeCandidateTargetIntegral,
    veluThreeCandidateTarget]

instance veluThreeCandidateTarget_isElliptic :
    veluThreeCandidateTarget.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [veluThreeCandidateTarget, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def veluThreeCandidateX (x : ℚ) : ℚ :=
  (x ^ 3 + 28 * x + 49) / x ^ 2

def veluThreeCandidateY (x y : ℚ) : ℚ :=
  (x ^ 3 * y - 28 * x * y - 98 * y - 112 * x ^ 2 -
      392 * x - 343) / x ^ 3

private theorem threeTorsionCurve_equation
    {x y : ℚ}
    (h : threeTorsionCurve.toAffine.Nonsingular x y) :
    y ^ 2 + 4 * x * y + 7 * y = x ^ 3 := by
  have heq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  norm_num [threeTorsionCurve] at heq
  exact heq

theorem veluThreeCandidate_equation
    {x y : ℚ} (hx : x ≠ 0)
    (hcurve : y ^ 2 + 4 * x * y + 7 * y = x ^ 3) :
    veluThreeCandidateY x y ^ 2 +
        4 * veluThreeCandidateX x * veluThreeCandidateY x y +
        7 * veluThreeCandidateY x y =
      veluThreeCandidateX x ^ 3 - 140 * veluThreeCandidateX x - 791 := by
  simp only [veluThreeCandidateX, veluThreeCandidateY]
  field_simp [hx]
  linear_combination
    (x ^ 3 - 28 * x - 98) ^ 2 * hcurve

private theorem veluThreeCandidate_nonsingular
    {x y : ℚ}
    (h : threeTorsionCurve.toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    veluThreeCandidateTarget.toAffine.Nonsingular
      (veluThreeCandidateX x) (veluThreeCandidateY x y) := by
  apply veluThreeCandidateTarget.toAffine.equation_iff_nonsingular.mp
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [veluThreeCandidateTarget]
  simpa only [sub_eq_add_neg] using
    veluThreeCandidate_equation hx (threeTorsionCurve_equation h)

noncomputable def veluThreeCandidatePointFun :
    threeTorsionCurve.toAffine.Point →
      veluThreeCandidateTarget.toAffine.Point
  | .zero => .zero
  | .some x y h =>
      if hx : x = 0 then .zero
      else .some (veluThreeCandidateX x) (veluThreeCandidateY x y)
        (veluThreeCandidate_nonsingular h hx)

@[simp] theorem veluThreeCandidatePointFun_zero :
    veluThreeCandidatePointFun 0 = 0 :=
  rfl

@[simp] theorem veluThreeCandidatePointFun_threeTorsionOrigin :
    veluThreeCandidatePointFun threeTorsionOrigin = 0 := by
  simp [veluThreeCandidatePointFun, threeTorsionOrigin]
  rfl

@[simp] theorem veluThreeCandidatePointFun_neg_threeTorsionOrigin :
    veluThreeCandidatePointFun (-threeTorsionOrigin) = 0 := by
  rw [threeTorsionOrigin,
    WeierstrassCurve.Affine.Point.neg_some]
  simp [veluThreeCandidatePointFun]
  rfl

theorem veluThreeCandidatePointFun_eq_zero_iff
    (P : threeTorsionCurve.toAffine.Point) :
    veluThreeCandidatePointFun P = 0 ↔
      P = 0 ∨ P = threeTorsionOrigin ∨
        P = -threeTorsionOrigin := by
  cases P with
  | zero =>
      constructor
      · intro
        exact Or.inl rfl
      · intro
        exact veluThreeCandidatePointFun_zero
  | some x y h =>
      by_cases hx : x = 0
      · subst x
        have hcurve := threeTorsionCurve_equation h
        norm_num at hcurve
        have hfactor : y * (y + 7) = 0 := by
          nlinarith
        rcases mul_eq_zero.mp hfactor with hy | hy
        · subst y
          have hP :
              (WeierstrassCurve.Affine.Point.some 0 0 h :
                threeTorsionCurve.toAffine.Point) =
                threeTorsionOrigin := by
            apply WeierstrassCurve.Affine.Point.some_eq_some
              threeTorsionCurve <;> rfl
          rw [hP]
          simp
        · have hy' : y = -7 := by linarith
          subst y
          have hP :
              (WeierstrassCurve.Affine.Point.some 0 (-7) h :
                threeTorsionCurve.toAffine.Point) =
                -threeTorsionOrigin := by
            rw [threeTorsionOrigin,
              WeierstrassCurve.Affine.Point.neg_some]
            apply WeierstrassCurve.Affine.Point.some_eq_some
              threeTorsionCurve
            · rfl
            · norm_num [WeierstrassCurve.Affine.negY,
                threeTorsionCurve]
          rw [hP]
          simp
      · simp [veluThreeCandidatePointFun, hx,
          threeTorsionOrigin,
          WeierstrassCurve.Affine.Point.neg_some]

theorem eval_veluThreeCandidateTarget_Psi_three (x : ℚ) :
    Polynomial.eval x veluThreeCandidateTarget.Ψ₃ =
      (3 * x + 16) * (x ^ 3 - 252 * x - 1771) := by
  simp only [WeierstrassCurve.Ψ₃, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat,
    veluThreeCandidateTarget, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

private theorem cubic_threeKernel_ne_zero (x : ℚ) :
    x ^ 3 - 252 * x - 1771 ≠ 0 := by
  intro hx
  let p : Polynomial ℤ :=
    Polynomial.X ^ 3 - Polynomial.C 252 * Polynomial.X -
      Polynomial.C 1771
  have hroot : Polynomial.aeval x p = 0 := by
    simpa [p, map_ofNat] using hx
  have hdeg : p.natDegree = 3 := by
    dsimp only [p]
    compute_degree <;> norm_num
  have hlc : p.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg]
    norm_num [p, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
  have hd : ((IsFractionRing.den ℤ x : ℤ)) ∣ 1 := by
    simpa only [hlc] using den_dvd_of_is_root hroot
  have hdAbs :
      ((IsFractionRing.den ℤ x : ℤ)).natAbs = 1 := by
    simpa using (Int.natAbs_dvd_natAbs.mpr hd)
  have hdCases :
      (IsFractionRing.den ℤ x : ℤ) = 1 ∨
        (IsFractionRing.den ℤ x : ℤ) = -1 := by
    rcases Int.natAbs_eq
      (IsFractionRing.den ℤ x : ℤ) with h | h
    · left
      rw [hdAbs] at h
      norm_num at h ⊢
      exact h
    · right
      rw [hdAbs] at h
      norm_num at h ⊢
      exact h
  have hnoRoot :
      ∀ z : ZMod 13,
        z ^ 3 - 252 * z - 1771 ≠ 0 := by
    decide
  have noIntRoot (m : ℤ) :
      m ^ 3 - 252 * m - 1771 ≠ 0 := by
    intro hm
    have hmMod :=
      congrArg (fun z : ℤ ↦ (z : ZMod 13)) hm
    push_cast at hmMod
    exact hnoRoot _ hmMod
  have hrepr := IsFractionRing.mk'_num_den' ℤ x
  rcases hdCases with hdOne | hdNeg
  · rw [hdOne] at hrepr
    norm_num at hrepr
    apply noIntRoot (IsFractionRing.num ℤ x)
    rw [← hrepr] at hx
    exact_mod_cast hx
  · rw [hdNeg] at hrepr
    norm_num at hrepr
    apply noIntRoot (-IsFractionRing.num ℤ x)
    rw [← hrepr] at hx
    have hdiv :
        (IsFractionRing.num ℤ x : ℚ) / (-1 : ℚ) =
          -(IsFractionRing.num ℤ x : ℚ) := by
      ring
    rw [hdiv] at hx
    exact_mod_cast hx

private theorem linear_threeKernel_impossible
    {x y : ℚ}
    (hP : veluThreeCandidateTarget.toAffine.Nonsingular x y)
    (hx : 3 * x + 16 = 0) : False := by
  have hx' : x = -16 / 3 := by linarith
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [veluThreeCandidateTarget, hx'] at hcurve
  nlinarith [sq_nonneg (6 * y - 43)]

theorem veluThreeCandidateTarget_eq_zero_of_three_nsmul_eq_zero
    (P : veluThreeCandidateTarget.toAffine.Point)
    (hP : (3 : ℕ) • P = 0) :
    P = 0 := by
  cases P with
  | zero => rfl
  | some x y hxy =>
      exfalso
      have hroot :=
        (MazurTorsion.ThreeTorsion.three_nsmul_some_eq_zero_iff
          veluThreeCandidateTarget hxy).mp hP
      rw [eval_veluThreeCandidateTarget_Psi_three] at hroot
      rcases mul_eq_zero.mp hroot with hlinear | hcubic
      · exact linear_threeKernel_impossible hxy hlinear
      · exact cubic_threeKernel_ne_zero x hcubic

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

instance :
    (redCurve atThree
      veluThreeCandidateTargetIntegral).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change
    (veluThreeCandidateTargetIntegral.map
      (algebraMap ℤ
        (ℤ ⧸ atThree.asIdeal))).Δ ≠ 0
  rw [Ne, WeierstrassCurve.map_Δ,
    Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem,
    atThree_asIdeal, Ideal.mem_span_singleton]
  norm_num [veluThreeCandidateTargetIntegral_discriminant]

def veluThreeCandidateTargetModThree : WeierstrassCurve (ZMod 3) :=
  ⟨4, 0, 7, -140, -791⟩

instance : veluThreeCandidateTargetModThree.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

private theorem veluThreeCandidateTargetBaseChange_modThree :
    ((veluThreeCandidateTargetIntegral.toAffine ⁄ (ZMod 3)) :
      WeierstrassCurve _).toAffine =
        veluThreeCandidateTargetModThree.toAffine := by
  ext <;> decide +kernel

noncomputable def veluThreeCandidateTargetReducedPointEquiv :
    (redCurve atThree
        veluThreeCandidateTargetIntegral).Point ≃+
      veluThreeCandidateTargetModThree.toAffine.Point :=
  (WeierstrassCurve.Affine.Point.mapEquiv
      (W' := veluThreeCandidateTargetIntegral.toAffine)
      residueThreeAlgEquiv).trans
    (WeierstrassCurve.Affine.Point.congr
      veluThreeCandidateTargetBaseChange_modThree)

noncomputable instance :
    Finite
      (redCurve atThree
        veluThreeCandidateTargetIntegral).Point :=
  .of_equiv veluThreeCandidateTargetModThree.toAffine.Point
    veluThreeCandidateTargetReducedPointEquiv.symm.toEquiv

theorem card_veluThreeCandidateTargetRedCurve_three :
    Nat.card
      (redCurve atThree
        veluThreeCandidateTargetIntegral).Point = 3 := by
  calc
    Nat.card
        (redCurve atThree
          veluThreeCandidateTargetIntegral).Point =
        Fintype.card
          veluThreeCandidateTargetModThree.toAffine.Point :=
      (Nat.card_congr
        veluThreeCandidateTargetReducedPointEquiv.toEquiv).trans
          Nat.card_eq_fintype_card
    _ = 3 := by decide

private theorem three_mem_targetIntPrime :
    (3 : ℤ) ∈ atThree.asIdeal :=
  three_mem_atThree

private theorem three_not_mem_targetIntPrime_sq :
    (3 : ℤ) ∉ atThree.asIdeal ^ (3 - 1) :=
  three_not_mem_atThree_pow_two

theorem veluThreeCandidateTarget_torsion_eq_zero
    (P : veluThreeCandidateTarget.toAffine.Point)
    (hP : IsOfFinAddOrder P) :
    P = 0 := by
  have hdvd :
      addOrderOf P ∣ 3 := by
    rw [← card_veluThreeCandidateTargetRedCurve_three]
    exact addOrderOf_dvd_natCard_red
      atThree
      map_veluThreeCandidateTargetIntegral
      (by decide) three_mem_targetIntPrime
      three_not_mem_targetIntPrime_sq hP
  have hpos : 0 < addOrderOf P :=
    addOrderOf_pos_iff.mpr hP
  have hcases : addOrderOf P = 1 ∨ addOrderOf P = 3 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hneTwo : addOrderOf P ≠ 2 := by
      intro htwo
      rw [htwo] at hdvd
      norm_num at hdvd
    omega
  rcases hcases with horder | horder
  · exact AddMonoid.addOrderOf_eq_one_iff.mp horder
  · apply veluThreeCandidateTarget_eq_zero_of_three_nsmul_eq_zero P
    rw [← horder]
    exact addOrderOf_nsmul_eq_zero P

end MazurTorsion.OrderThirtyFive
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X39 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D38 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/Kubert/OrderEighteenModel.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderNineParameterD (b c : ℚ) : ℚ :=
  c ^ 2 / (b - c)

def orderEighteenAuxiliaryS (b c r : ℚ) : ℚ :=
  ((1 - c) * r - b) / (2 * r * c)

def orderEighteenAuxiliaryPolynomial (d s : ℚ) : ℚ :=
  (2 * s + 1) *
      (d ^ 2 * (d - 1) * s ^ 2 - (d ^ 2 - d + 1)) -
    s ^ 2

def orderEighteenModelX (d s : ℚ) : ℚ :=
  (d - s + 2 * d * s) / (1 + d * s)

def orderEighteenModelY (d s : ℚ) : ℚ :=
  let X := orderEighteenModelX d s
  2 * X * d - (X ^ 3 - 2 * X ^ 2 + 3 * X - 1)

def orderEighteenHyperellipticPolynomial (X : ℚ) : ℚ :=
  X ^ 6 - 4 * X ^ 5 + 10 * X ^ 4 - 10 * X ^ 3 +
    5 * X ^ 2 - 2 * X + 1

lemma orderNinePolynomial_eq_difference_form (b c : ℚ) :
    orderNinePolynomial b c =
      c ^ 5 - (b - c) * c ^ 3 - (b - c) ^ 3 := by
  simp only [orderNinePolynomial]
  ring

lemma orderNineParameterD_ne_zero
    (b c : ℚ) (hc : c ≠ 0) (hbc : b ≠ c) :
    orderNineParameterD b c ≠ 0 := by
  exact div_ne_zero (pow_ne_zero 2 hc) (sub_ne_zero.mpr hbc)

theorem orderNine_parameterization
    (b c : ℚ) (hc : c ≠ 0) (hbc : b ≠ c)
    (hnine : orderNinePolynomial b c = 0) :
    c =
        orderNineParameterD b c ^ 2 *
          (orderNineParameterD b c - 1) ∧
      b =
        c *
          (orderNineParameterD b c ^ 2 -
            orderNineParameterD b c + 1) := by
  let d := orderNineParameterD b c
  have hnine' :
      c ^ 5 - (b - c) * c ^ 3 - (b - c) ^ 3 = 0 := by
    rw [← orderNinePolynomial_eq_difference_form]
    exact hnine
  have hcparam : c = d ^ 2 * (d - 1) := by
    dsimp [d, orderNineParameterD]
    field_simp [sub_ne_zero.mpr hbc]
    ring_nf at hnine' ⊢
    linear_combination -hnine'
  have hbparam : b = c * (d ^ 2 - d + 1) := by
    dsimp [d, orderNineParameterD]
    field_simp [sub_ne_zero.mpr hbc]
    ring_nf at hnine' ⊢
    linear_combination -hnine'
  exact ⟨hcparam, hbparam⟩

lemma orderNineParameterD_ne_one
    (b c : ℚ) (hc : c ≠ 0) (hbc : b ≠ c)
    (hnine : orderNinePolynomial b c = 0) :
    orderNineParameterD b c ≠ 1 := by
  intro hd1
  have hcparam :=
    (orderNine_parameterization b c hc hbc hnine).1
  rw [hd1] at hcparam
  norm_num at hcparam
  exact hc hcparam

lemma root_ne_zero_of_tateTwoDivisionPolynomial
    (b c r : ℚ) (hb : b ≠ 0)
    (htwo : tateTwoDivisionPolynomial b c r = 0) :
    r ≠ 0 := by
  intro hr
  subst r
  simp [tateTwoDivisionPolynomial, hb] at htwo

theorem orderEighteenAuxiliaryPolynomial_eq_zero
    (b c r d : ℚ) (hc : c ≠ 0) (hr : r ≠ 0)
    (hcparam : c = d ^ 2 * (d - 1))
    (hbparam : b = c * (d ^ 2 - d + 1))
    (htwo : tateTwoDivisionPolynomial b c r = 0) :
    orderEighteenAuxiliaryPolynomial d
        (orderEighteenAuxiliaryS b c r) = 0 := by
  calc
    orderEighteenAuxiliaryPolynomial d
          (orderEighteenAuxiliaryS b c r) =
        -(d ^ 2 - d + 1) *
            tateTwoDivisionPolynomial b c r /
          (4 * r ^ 3 * c) := by
      simp only [orderEighteenAuxiliaryPolynomial,
        orderEighteenAuxiliaryS, tateTwoDivisionPolynomial]
      field_simp [hr, hc]
      rw [hbparam, hcparam]
      ring
    _ = 0 := by rw [htwo]; simp

lemma one_add_mul_ne_zero_of_orderEighteenAuxiliary
    (d s : ℚ) (hd : d ≠ 0) (hd1 : d ≠ 1)
    (haux : orderEighteenAuxiliaryPolynomial d s = 0) :
    1 + d * s ≠ 0 := by
  intro hden
  have hs : s = -1 / d := by
    field_simp [hd]
    linear_combination hden
  have hspecial :
      orderEighteenAuxiliaryPolynomial d (-1 / d) =
        -(d - 1) ^ 4 / d ^ 2 := by
    simp only [orderEighteenAuxiliaryPolynomial]
    field_simp [hd]
    ring
  rw [hs, hspecial] at haux
  have hpow : (d - 1) ^ 4 = 0 := by
    field_simp [hd] at haux
    exact neg_eq_zero.mp (by simpa using haux)
  exact (pow_ne_zero 4 (sub_ne_zero.mpr hd1)) hpow

theorem orderEighteenModel_equation
    (d s : ℚ) (hden : 1 + d * s ≠ 0)
    (haux : orderEighteenAuxiliaryPolynomial d s = 0) :
    orderEighteenModelY d s ^ 2 =
      orderEighteenHyperellipticPolynomial
        (orderEighteenModelX d s) := by
  have hidentity :
      orderEighteenModelY d s ^ 2 -
          orderEighteenHyperellipticPolynomial
            (orderEighteenModelX d s) =
        4 * (d - 1) ^ 2 *
            (2 * d * s + d - s) *
            orderEighteenAuxiliaryPolynomial d s /
          (1 + d * s) ^ 4 := by
    simp only [orderEighteenModelY, orderEighteenModelX,
      orderEighteenHyperellipticPolynomial,
      orderEighteenAuxiliaryPolynomial]
    field_simp [hden]
    ring
  apply sub_eq_zero.mp
  calc
    orderEighteenModelY d s ^ 2 -
          orderEighteenHyperellipticPolynomial
            (orderEighteenModelX d s) =
        4 * (d - 1) ^ 2 *
            (2 * d * s + d - s) *
            orderEighteenAuxiliaryPolynomial d s /
          (1 + d * s) ^ 4 := hidentity
    _ = 0 := by rw [haux]; simp

lemma orderEighteenModelX_ne_zero
    (d s : ℚ) (hd1 : d ≠ 1)
    (hden : 1 + d * s ≠ 0)
    (haux : orderEighteenAuxiliaryPolynomial d s = 0) :
    orderEighteenModelX d s ≠ 0 := by
  intro hX
  have hnum : d - s + 2 * d * s = 0 := by
    simp only [orderEighteenModelX] at hX
    field_simp [hden] at hX
    simpa [mul_comm, mul_left_comm, mul_assoc] using hX
  have hcoef : 2 * d - 1 ≠ 0 := by
    intro hcoef
    have hdhalf : d = 1 / 2 := by linarith
    rw [hdhalf] at hnum
    norm_num at hnum
  have hs : s = -d / (2 * d - 1) := by
    apply (eq_div_iff hcoef).2
    linear_combination hnum
  have hspecial :
      orderEighteenAuxiliaryPolynomial d
          (-d / (2 * d - 1)) =
        -(d - 1) ^ 5 / (2 * d - 1) ^ 3 := by
    simp only [orderEighteenAuxiliaryPolynomial]
    field_simp [hcoef]
    ring
  rw [hs, hspecial] at haux
  have hpow : (d - 1) ^ 5 = 0 := by
    rcases (div_eq_zero_iff.mp haux) with hneg | hdenzero
    · exact neg_eq_zero.mp hneg
    · exact (pow_ne_zero 3 hcoef hdenzero).elim
  exact (pow_ne_zero 5 (sub_ne_zero.mpr hd1)) hpow

lemma orderEighteenModelX_ne_one
    (d s : ℚ) (hd : d ≠ 0) (hd1 : d ≠ 1)
    (hden : 1 + d * s ≠ 0)
    (haux : orderEighteenAuxiliaryPolynomial d s = 0) :
    orderEighteenModelX d s ≠ 1 := by
  intro hX
  have hnum :
      d - s + 2 * d * s = 1 + d * s := by
    simp only [orderEighteenModelX] at hX
    field_simp [hden] at hX
    simpa [mul_comm, mul_left_comm, mul_assoc] using hX
  have hfac : (d - 1) * (s + 1) = 0 := by
    linear_combination hnum
  have hsadd : s + 1 = 0 := by
    rcases mul_eq_zero.mp hfac with hdsub | hsadd
    · exact (sub_ne_zero.mpr hd1 hdsub).elim
    · exact hsadd
  have hs : s = -1 := by linarith
  have hspecial :
      orderEighteenAuxiliaryPolynomial d (-1) =
        -d * (d - 1) ^ 2 := by
    simp only [orderEighteenAuxiliaryPolynomial]
    ring
  rw [hs, hspecial] at haux
  rcases mul_eq_zero.mp haux with hnegd | hpow
  · exact hd (neg_eq_zero.mp hnegd)
  · exact (pow_ne_zero 2 (sub_ne_zero.mpr hd1)) hpow

theorem exists_orderEighteen_genusTwo_certificate
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 18) :
    ∃ b c u r d s : ℚ,
      u ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c ∧ r ≠ 0 ∧
      d = orderNineParameterD b c ∧ d ≠ 0 ∧ d ≠ 1 ∧
      c = d ^ 2 * (d - 1) ∧
      b = c * (d ^ 2 - d + 1) ∧
      s = orderEighteenAuxiliaryS b c r ∧
      orderNinePolynomial b c = 0 ∧
      tateTwoDivisionPolynomial b c r = 0 ∧
      orderEighteenAuxiliaryPolynomial d s = 0 ∧
      1 + d * s ≠ 0 ∧
      orderEighteenModelX d s ≠ 0 ∧
      orderEighteenModelX d s ≠ 1 ∧
      orderEighteenModelY d s ^ 2 =
        orderEighteenHyperellipticPolynomial
          (orderEighteenModelX d s) ∧
      u ^ 12 * E.Δ = (tateNormalCurve b c).Δ := by
  obtain ⟨b, c, u, r, hu, hb, hc, hbc, hnine, htwo, hdisc⟩ :=
    exists_tateOrderEighteen_certificate E Q hQ
  let d := orderNineParameterD b c
  let s := orderEighteenAuxiliaryS b c r
  have hd : d ≠ 0 :=
    orderNineParameterD_ne_zero b c hc hbc
  have hd1 : d ≠ 1 :=
    orderNineParameterD_ne_one b c hc hbc hnine
  obtain ⟨hcparam, hbparam⟩ :=
    orderNine_parameterization b c hc hbc hnine
  have hr : r ≠ 0 :=
    root_ne_zero_of_tateTwoDivisionPolynomial b c r hb htwo
  have haux : orderEighteenAuxiliaryPolynomial d s = 0 :=
    orderEighteenAuxiliaryPolynomial_eq_zero
      b c r d hc hr hcparam hbparam htwo
  have hden : 1 + d * s ≠ 0 :=
    one_add_mul_ne_zero_of_orderEighteenAuxiliary
      d s hd hd1 haux
  have hX0 : orderEighteenModelX d s ≠ 0 :=
    orderEighteenModelX_ne_zero d s hd1 hden haux
  have hX1 : orderEighteenModelX d s ≠ 1 :=
    orderEighteenModelX_ne_one d s hd hd1 hden haux
  have hmodel :
      orderEighteenModelY d s ^ 2 =
        orderEighteenHyperellipticPolynomial
          (orderEighteenModelX d s) :=
    orderEighteenModel_equation d s hden haux
  exact
    ⟨b, c, u, r, d, s, hu, hb, hc, hbc, hr, rfl, hd, hd1,
      hcparam, hbparam, rfl, hnine, htwo, haux, hden, hX0, hX1,
      hmodel, hdisc⟩

theorem rationalPoint_addOrderOf_ne_eighteen_of_noNoncuspidalPoint
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point)
    (hNoNoncuspidal :
      ∀ x y : ℚ, x ≠ 0 → x ≠ 1 →
        y ^ 2 = orderEighteenHyperellipticPolynomial x → False) :
    addOrderOf Q ≠ 18 := by
  intro hQ
  obtain ⟨_b, _c, _u, _r, d, s, _hu, _hb, _hc, _hbc, _hr,
    _hd, _hd0, _hd1, _hcparam, _hbparam, _hs, _hnine, _htwo,
    _haux, _hden, hX0, hX1, hcurve, _hdisc⟩ :=
    exists_orderEighteen_genusTwo_certificate E Q hQ
  exact hNoNoncuspidal
    (orderEighteenModelX d s) (orderEighteenModelY d s)
    hX0 hX1 hcurve

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D38 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NCert === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyPolynomialData.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenIsogenyPolynomialData

noncomputable def kernelPolynomial (d : ℚ) : ℚ[X] :=
  X * (X - C (orderSevenB d)) * (X - C (orderSevenC d))

noncomputable def veluXPolynomial (d : ℚ) : ℚ[X] :=
  X ^ 7 - C (2 * d * (d - 1) * (d + 1)) * X ^ 6 +
    C (d * (d - 1) *
      (d ^ 5 + 2 * d ^ 4 - 3 * d ^ 3 + 5 * d ^ 2 - 7 * d + 1)) *
        X ^ 5 -
    C (d ^ 3 * (d - 1) ^ 2 *
      (6 * d ^ 4 - 9 * d ^ 3 + 12 * d ^ 2 - 13 * d - 1)) * X ^ 4 +
    C (d ^ 4 * (d - 1) ^ 3 *
      (d ^ 5 + d ^ 4 + 4 * d ^ 3 - 8 * d ^ 2 - 7 * d - 1)) * X ^ 3 -
    C (d ^ 6 * (d - 1) ^ 4 * (d + 1) *
      (3 * d ^ 2 - 5 * d - 3)) * X ^ 2 +
    C (d ^ 8 * (d - 1) ^ 5 * (d ^ 2 - 3 * d - 3)) * X +
    C (d ^ 10 * (d - 1) ^ 6)

@[simp] theorem kernelPolynomial_eval (d x : ℚ) :
    (kernelPolynomial d).eval x = orderSevenKernelPolynomial d x := by
  simp [kernelPolynomial, orderSevenKernelPolynomial]

@[simp] theorem veluXPolynomial_eval (d x : ℚ) :
    (veluXPolynomial d).eval x = orderSevenVeluXNumerator d x := by
  simp [veluXPolynomial, orderSevenVeluXNumerator]

end MazurTorsion.Kubert.OrderSevenIsogenyPolynomialData

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingCertificateData.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open Polynomial

namespace MazurTorsion.Kubert.OrderSevenDoublingCertificate

noncomputable def sourceCompletedCubicPolynomial (d : ℚ) : ℚ[X] :=
  C 4 * X ^ 3 + C (orderSevenFamily d).b₂ * X ^ 2 +
    C (2 * (orderSevenFamily d).b₄) * X + C (orderSevenFamily d).b₆

noncomputable def sourceDoubleXPolynomial (d : ℚ) : ℚ[X] :=
  X ^ 4 - C (orderSevenFamily d).b₄ * X ^ 2 -
    C (2 * (orderSevenFamily d).b₆) * X - C (orderSevenFamily d).b₈

noncomputable abbrev kernelPolynomial :=
  OrderSevenIsogenyPolynomialData.kernelPolynomial

noncomputable abbrev veluXPolynomial :=
  OrderSevenIsogenyPolynomialData.veluXPolynomial

noncomputable def veluXHomogeneousPolynomial
    (d : ℚ) (u v : ℚ[X]) : ℚ[X] :=
  u ^ 7 - C (2 * d * (d - 1) * (d + 1)) * u ^ 6 * v +
    C (d * (d - 1) *
      (d ^ 5 + 2 * d ^ 4 - 3 * d ^ 3 + 5 * d ^ 2 - 7 * d + 1)) *
        u ^ 5 * v ^ 2 -
    C (d ^ 3 * (d - 1) ^ 2 *
      (6 * d ^ 4 - 9 * d ^ 3 + 12 * d ^ 2 - 13 * d - 1)) *
        u ^ 4 * v ^ 3 +
    C (d ^ 4 * (d - 1) ^ 3 *
      (d ^ 5 + d ^ 4 + 4 * d ^ 3 - 8 * d ^ 2 - 7 * d - 1)) *
        u ^ 3 * v ^ 4 -
    C (d ^ 6 * (d - 1) ^ 4 * (d + 1) *
      (3 * d ^ 2 - 5 * d - 3)) * u ^ 2 * v ^ 5 +
    C (d ^ 8 * (d - 1) ^ 5 * (d ^ 2 - 3 * d - 3)) * u * v ^ 6 +
    C (d ^ 10 * (d - 1) ^ 6) * v ^ 7

noncomputable def doubleXHomogeneousPolynomial
    (W : WeierstrassCurve ℚ) (u v : ℚ[X]) : ℚ[X] :=
  u ^ 4 - C W.b₄ * u ^ 2 * v ^ 2 - C (2 * W.b₆) * u * v ^ 3 -
    C W.b₈ * v ^ 4

namespace Internal

lemma left_degree (d : ℚ) :
    (veluXHomogeneousPolynomial d (sourceDoubleXPolynomial d)
      (sourceCompletedCubicPolynomial d)).natDegree ≤ 28 := by
  unfold veluXHomogeneousPolynomial sourceDoubleXPolynomial
    sourceCompletedCubicPolynomial
  compute_degree

lemma right_degree (d : ℚ) :
    (doubleXHomogeneousPolynomial (orderSevenQuotient d)
      (veluXPolynomial d) (kernelPolynomial d ^ 2)).natDegree ≤ 28 := by
  unfold doubleXHomogeneousPolynomial veluXPolynomial kernelPolynomial
    OrderSevenIsogenyPolynomialData.veluXPolynomial
    OrderSevenIsogenyPolynomialData.kernelPolynomial
  compute_degree

def EvalCertificate (d n : ℚ) : Prop :=
  (veluXHomogeneousPolynomial d (sourceDoubleXPolynomial d)
    (sourceCompletedCubicPolynomial d)).eval n =
  (doubleXHomogeneousPolynomial (orderSevenQuotient d)
    (veluXPolynomial d) (kernelPolynomial d ^ 2)).eval n

end Internal

end MazurTorsion.Kubert.OrderSevenDoublingCertificate
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NCert === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NParity === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

namespace MazurTorsion.Kubert

/- In primitive coordinates the cubic m³ − 8m²n + 5mn² + n³ is
   odd and mn(m−n) is even. Thus the Fricke parameter cannot agree
   with a level seven parameter of a rational marked point. -/
private lemma homogeneous_pair (d : ℚ) :
    ∃ a b : ℤ, ∃ t : ℚ, t ≠ 0 ∧ (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 0 ∧
      (a : ℚ) = (d^3 - 8*d^2 + 5*d + 1)*t ∧ (b : ℚ) = d*(d-1)*t := by
  let m := d.num
  let n := (d.den : ℤ)
  have hmn : IsCoprime m n := Rat.isCoprime_num_den d
  have hn : (n : ℚ) ≠ 0 := by dsimp [n]; exact_mod_cast d.den_ne_zero
  have hd : d = (m : ℚ) / n := by simpa [m,n] using d.num_div_den.symm
  have hnon : (m : ZMod 2) ≠ 0 ∨ (n : ZMod 2) ≠ 0 := by
    by_contra! hzero
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
    have : IsUnit (2 : ℤ) := hmn.isUnit_of_dvd' hzero.1 hzero.2
    norm_num [Int.isUnit_iff] at this
  have hpar : ∀ u v : ZMod 2, (u ≠ 0 ∨ v ≠ 0) →
      u^3 - 8*u^2*v + 5*u*v^2 + v^3 = 1 ∧ u*(u-v)*v = 0 := by decide
  refine ⟨m^3 - 8*m^2*n + 5*m*n^2 + n^3, m*(m-n)*n, (n : ℚ)^3, pow_ne_zero _ hn, ?_, ?_, ?_, ?_⟩
  · push_cast
    exact (hpar _ _ hnon).1
  · push_cast
    exact (hpar _ _ hnon).2
  · push_cast
    rw [hd]
    field_simp
  · push_cast
    rw [hd]
    field_simp

theorem fricke_ne_tate (d e : ℚ) (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    orderSevenFrickeParameter d ≠
      49 * e * (e - 1) / (e^3 - 8*e^2 + 5*e + 1) := by
  obtain ⟨a,b,t,_,ha,hb,haq,hbq⟩ := homogeneous_pair d
  obtain ⟨c,f,u,_,hc,hf,hcq,hfq⟩ := homogeneous_pair e
  have he : e^3 - 8*e^2 + 5*e + 1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hcq
    have hc0 : c = 0 := by exact_mod_cast hcq
    rw [hc0, Int.cast_zero] at hc
    exact zero_ne_one hc
  intro h
  unfold orderSevenFrickeParameter at h
  have hcross := (div_eq_div_iff (mul_ne_zero hd0 (sub_ne_zero.mpr hd1)) he).mp h
  have hq : (a : ℚ)*c = 49*b*f := by
    rw [haq,hcq,hbq,hfq]
    linear_combination (t*u) * hcross
  have hi : a*c = 49*b*f := by exact_mod_cast hq
  have hz := congrArg (fun z : ℤ ↦ (z : ZMod 2)) hi
  push_cast at hz
  rw [ha,hc,hb,hf] at hz
  norm_num at hz

theorem fricke_ne_residual (d x y : ℚ) (hd0 : d ≠ 0) (hd1 : d ≠ 1) :
    orderSevenFrickeParameter d ≠ orderSevenResidualHauptmodul d x y :=
  fricke_ne_tate d (pointTateParameter (orderSevenQuotient d)
    (orderSevenVeluX d x) (orderSevenVeluY d x y)) hd0 hd1

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NParity === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalProducts === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion

variable (E : WeierstrassCurve ℚ)

theorem rationalTorsion_forbids_zmod_two_prod_ten_of_quartic
    [E.IsElliptic]
    (hquartic : ExceptionalTwoTen.NoExceptionalQuartic_MCE) :
    ForbidsEmbedding (ZMod 2 × ZMod 10) (RationalTorsion E) :=
  (ExceptionalTwoTen.forbidsEmbedding_zmod_two_prod_ten_of_quartic hquartic E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem forbidsEmbedding_zmod_two_prod_ten
    [E.IsElliptic] :
    ForbidsEmbedding (ZMod 2 × ZMod 10) (E⁄ℚ).Point :=
  ExceptionalTwoTen.forbidsEmbedding_zmod_two_prod_ten_of_quartic
    ExceptionalTwoTen.noExceptionalQuartic E

theorem rationalTorsion_forbids_zmod_two_prod_ten
    [E.IsElliptic] :
    ForbidsEmbedding (ZMod 2 × ZMod 10) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_prod_ten E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem forbidsEmbedding_zmod_two_prod_twelve_of_quartic
    (hquartic : ExceptionalQuarticIsTrivial) :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (E⁄ℚ).Point :=
  fun φ => not_injective_zmod_two_twelve_of_quartic hquartic E φ

theorem rationalTorsion_forbids_zmod_two_prod_twelve_of_quartic
    (hquartic : ExceptionalQuarticIsTrivial) :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_prod_twelve_of_quartic E hquartic).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem forbidsEmbedding_zmod_two_prod_twelve_of_cubic
    (hcubic : ExceptionalCubicIsTrivial) :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (E⁄ℚ).Point :=
  fun φ => not_injective_zmod_two_twelve_of_cubic hcubic E φ

theorem rationalTorsion_forbids_zmod_two_prod_twelve_of_cubic
    (hcubic : ExceptionalCubicIsTrivial) :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_prod_twelve_of_cubic E hcubic).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem forbidsEmbedding_zmod_two_prod_twelve :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (E⁄ℚ).Point :=
  forbidsEmbedding_zmod_two_prod_twelve_of_cubic E
    ExceptionalCubic.exceptionalCubicIsTrivial

theorem rationalTorsion_forbids_zmod_two_prod_twelve :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_prod_twelve E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

end MazurTorsion
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalProducts === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFourteen === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

theorem no_rational_point_of_order_fourteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 14 := by
  intro hQ
  obtain ⟨b, c, hmodel, hU0, hU4, hU8⟩ :=
    exists_orderFourteenModel_of_exact_order E Q hQ
  rcases
      XOneFourteen.point_abscissa_eq_zero_four_or_eight
        hmodel with h | h | h
  · exact hU0 h
  · exact hU4 h
  · exact hU8 h

theorem rationalPoint_addOrderOf_ne_fourteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 14 :=
  no_rational_point_of_order_fourteen E Q

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFourteen === -/
