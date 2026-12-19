module

public import EHP.QuadraticZeroCount

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem realQuadraticZeroCount_missing_integral (a b c : ℝ) (ha : a ≠ 0)
    (hab : a^2 + b^2 = 1) :
    (∫⁻ h : ℝ, (2 : ℝ≥0∞) -
      realQuadraticZeroCount a (2*b*h) (c-a*h^2)) =
        ENNReal.ofReal (4 * Real.sqrt (a*c)) := by
  rw [lintegral_congr_ae (realQuadraticZeroCount_ae_parameter a b c ha hab),
    lintegral_indicator measurableSet_Ioo, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [show Real.sqrt (a*c) - -Real.sqrt (a*c) = 2 * Real.sqrt (a*c) by ring]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  norm_num
  ring

theorem quadratic_angular_count (A : ℂ) (φ θ h : ℝ) :
    polynomialAngularCount (X^2 + C A) φ θ h =
      realQuadraticZeroCount (Real.sin (2*θ-φ))
        (2 * Real.cos (2*θ-φ) * h)
        ((Complex.exp (-(φ:ℂ)*Complex.I)*A).im -
          Real.sin (2*θ-φ)*h^2) := by
  have he : Complex.exp (-(φ:ℂ)*Complex.I) *
      (Complex.exp ((θ:ℂ)*Complex.I))^2 =
      Complex.exp (((2*θ-φ:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hv (x : ℝ) :
      (Complex.exp (-(φ:ℂ)*Complex.I) *
        (X^2 + C A).eval (Complex.exp ((θ:ℂ)*Complex.I) *
          ((x:ℂ)+(h:ℂ)*Complex.I))).im =
        Real.sin (2*θ-φ) * (x*x) + (2*Real.cos (2*θ-φ)*h)*x +
          ((Complex.exp (-(φ:ℂ)*Complex.I)*A).im - Real.sin (2*θ-φ)*h^2) := by
    simp only [eval_add, eval_pow, eval_X, eval_C]
    have hp : Complex.exp (-(φ:ℂ)*Complex.I) *
        ((Complex.exp ((θ:ℂ)*Complex.I) * ((x:ℂ)+(h:ℂ)*Complex.I))^2 + A) =
        Complex.exp (((2*θ-φ:ℝ):ℂ)*Complex.I) * ((x:ℂ)+(h:ℂ)*Complex.I)^2 +
          Complex.exp (-(φ:ℂ)*Complex.I)*A := by
      calc
        _ = (Complex.exp (-(φ:ℂ)*Complex.I) *
          (Complex.exp ((θ:ℂ)*Complex.I))^2) * ((x:ℂ)+(h:ℂ)*Complex.I)^2 +
            Complex.exp (-(φ:ℂ)*Complex.I)*A := by ring
        _ = _ := by rw [he]
    rw [hp]
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.exp_im, Complex.exp_re]
    ring
  unfold polynomialAngularCount targetAngleCount realQuadraticZeroCount
  simp_rw [hv]

theorem quadratic_angular_missing_integral (A : ℂ) (φ θ : ℝ)
    (hθ : Real.sin (2*θ-φ) ≠ 0) :
    (∫⁻ h : ℝ, (2 : ℝ≥0∞) -
      polynomialAngularCount (X^2 + C A) φ θ h) =
      ENNReal.ofReal (4 * Real.sqrt
        (Real.sin (2*θ-φ) * (Complex.exp (-(φ:ℂ)*Complex.I)*A).im)) := by
  simp_rw [quadratic_angular_count]
  exact realQuadraticZeroCount_missing_integral _ _ _ hθ
    (Real.sin_sq_add_cos_sq _)

end EHP

