import Conjectures.TriangleLogSaving.Bh03.Disk

/-! Gaussian inversion on a vertical line for absolutely converging exponential series. -/

noncomputable section
open MeasureTheory Complex
namespace BH26

def gKernel (c u : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((u:ℂ) * w + (c:ℂ) * u * w ^ 2)

def gScale (c u : ℝ) : ℝ := Real.sqrt (c*u / Real.pi)

def gLine (B y : ℝ) : ℂ := (B:ℂ) + y * I

lemma gKernel_norm (c u B y : ℝ) :
    ‖gKernel c u (gLine B y)‖ =
      Real.exp (u * (B + c * B ^ 2 - c * y ^ 2)) := by
  rw [gKernel, Complex.norm_exp]
  congr 1
  simp [gLine, pow_two, Complex.mul_re, Complex.mul_im]
  ring

lemma gAtom_norm (B y x : ℝ) (a : ℂ) :
    ‖a * Complex.exp (-gLine B y * (x:ℂ))‖ = ‖a‖ * Real.exp (-B*x) := by
  simp [Complex.norm_exp, gLine]

lemma gKernel_integrable {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (B : ℝ) :
    Integrable (fun y => ‖gKernel c u (gLine B y)‖) := by
  have eq : ∀ y : ℝ, ‖gKernel c u (gLine B y)‖ =
      Real.exp (u*(B+c*B^2)) * Real.exp (-(c*u)*y^2) := by
    intro y
    rw [gKernel_norm, ← Real.exp_add]
    congr 1
    ring
  simp_rw [eq]
  exact (integrable_exp_neg_mul_sq (mul_pos hc hu)).const_mul _

private lemma gScale_cancel {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (gScale c u : ℂ) * ((Real.pi:ℂ) / ((c:ℂ)*u)) ^ (1 / 2 : ℂ) = 1 := by
  have eq : ((Real.pi:ℂ) / ((c:ℂ)*u)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / (c*u)) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [eq, ← Complex.ofReal_mul, gScale, ← Real.sqrt_mul (by positivity)]
  rw [show c * u / Real.pi * (Real.pi / (c*u)) = 1 by field_simp, Real.sqrt_one,
    Complex.ofReal_one]

private lemma gAtom_expand (c u B x y : ℝ) :
    gKernel c u (gLine B y) * Complex.exp (-gLine B y * (x:ℂ)) =
      Complex.exp (-((c:ℂ)*u) * (y:ℂ) ^ 2 +
        (I * (u - x + 2 * ((c:ℂ)*u) * B)) * y +
        ((u - x : ℂ)*B + (c:ℂ)*u*B^2)) := by
  rw [gKernel, ← Complex.exp_add, gLine]
  congr 1
  linear_combination (c:ℂ)*u*y^2 * Complex.I_sq

private lemma gAtom_complete {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (B x : ℝ) :
    ((u - x : ℂ)*B + (c:ℂ)*u*B^2) -
        (I * (u - x + 2 * ((c:ℂ)*u) * B)) ^ 2 / (4 * -((c:ℂ)*u)) =
      ((- (x - u)^2 / (4*c*u) : ℝ) : ℂ) := by
  rw [mul_pow, Complex.I_sq]
  push_cast
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  field_simp
  ring

theorem gAtom_integral {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (B x : ℝ) (a : ℂ) :
    (gScale c u : ℂ) * (∫ y : ℝ, gKernel c u (gLine B y) *
       (a * Complex.exp (-gLine B y * (x:ℂ)))) =
      a * (Real.exp (-(x-u)^2 / (4*c*u)) : ℂ) := by
  have neg : (-((c:ℂ)*u)).re < 0 := by simpa using mul_pos hc hu
  simp_rw [mul_left_comm (gKernel c u _) a, gAtom_expand]
  rw [integral_const_mul, integral_cexp_quadratic neg, neg_neg, gAtom_complete hc hu,
    Complex.ofReal_exp, mul_left_comm (gScale c u : ℂ) a, ← mul_assoc (gScale c u : ℂ),
    gScale_cancel hc hu, one_mul]

variable {ι : Type}

def gSum (a : ι → ℂ) (x : ι → ℝ) (w : ℂ) : ℂ :=
  ∑' n, a n * Complex.exp (-w * (x n : ℂ))

lemma gSum_norm {B : ℝ} {a : ι → ℂ} {x : ι → ℝ}
    (hs : Summable (fun n => ‖a n‖ * Real.exp (-B * x n))) (y : ℝ) :
    ‖gSum a x (gLine B y)‖ ≤ ∑' n, ‖a n‖ * Real.exp (-B * x n) := by
  apply le_trans (norm_tsum_le_tsum_norm (f := fun n => a n *
    Complex.exp (-gLine B y * (x n : ℂ))) ?_)
  · simp_rw [gAtom_norm]
    exact le_rfl
  · simp_rw [gAtom_norm]
    exact hs

lemma gLine_integrable {c u B : ℝ} (hc : 0 < c) (hu : 0 < u)
    {a : ι → ℂ} {x : ι → ℝ}
    (hs : Summable (fun n => ‖a n‖ * Real.exp (-B * x n))) :
    Integrable (fun y => gKernel c u (gLine B y) * gSum a x (gLine B y)) := by
  have cont : Continuous (fun y => gSum a x (gLine B y)) := by
    refine continuous_tsum (f := fun n y => a n * Complex.exp (-gLine B y * (x n : ℂ)))
      (fun n => ?_) hs (fun n y => (gAtom_norm B y (x n) (a n)).le)
    unfold gLine
    fun_prop
  have hk : Continuous (fun y => gKernel c u (gLine B y)) := by
    unfold gKernel gLine
    fun_prop
  refine ((gKernel_integrable hc hu B).mul_const (∑' n, ‖a n‖ * Real.exp (-B * x n))).mono'
    (hk.mul cont).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (gSum_norm hs y) (norm_nonneg _)

theorem gLine_inversion [Countable ι] {c u B : ℝ} (hc : 0 < c) (hu : 0 < u)
    {a : ι → ℂ} {x : ι → ℝ}
    (hs : Summable (fun n => ‖a n‖ * Real.exp (-B * x n))) :
    HasSum (fun n => a n * (Real.exp (-(x n - u)^2 / (4*c*u)) : ℂ))
      ((gScale c u : ℂ) * (∫ y : ℝ, gKernel c u (gLine B y) * gSum a x (gLine B y))) := by
  let f : ι → ℝ → ℂ := fun n y =>
    gKernel c u (gLine B y) * (a n * Complex.exp (-gLine B y * (x n : ℂ)))
  have hnorm (n : ι) (y : ℝ) : ‖f n y‖ =
      (‖a n‖ * Real.exp (-B * x n)) * ‖gKernel c u (gLine B y)‖ := by
    unfold f
    rw [norm_mul, gAtom_norm, mul_comm]
  have hi (n : ι) : Integrable (f n) := by
    have hcont : Continuous (f n) := by
      unfold f gKernel gLine
      fun_prop
    refine ((gKernel_integrable hc hu B).const_mul
      (‖a n‖ * Real.exp (-B * x n))).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun y => (hnorm n y).le)
  have hsum : Summable (fun n => ∫ y : ℝ, ‖f n y‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact hs.mul_right _
  have h := (hasSum_integral_of_summable_integral_norm hi hsum).mul_left (gScale c u : ℂ)
  simp only [f, gAtom_integral hc hu, tsum_mul_left] at h
  exact h

lemma gTail_bound {c u B H m K : ℝ} (hc : 0 < c) (hu : 1 ≤ u)
    (hH : 0 < H) (hK : 0 < K) (hm : B + c * B^2 - c * H^2 ≤ -m)
    {a : ι → ℂ} {x : ι → ℝ}
    (hs : Summable (fun n => ‖a n‖ * Real.exp (-B * x n)))
    (hsK : (∑' n, ‖a n‖ * Real.exp (-B * x n)) ≤ K) :
    ‖∫ y : ℝ in (Set.Ioc (-H) H)ᶜ, gKernel c u (gLine B y) * gSum a x (gLine B y)‖ ≤
      K * Real.exp (c*H^2) * Real.sqrt (Real.pi/c) * Real.exp (-m*u) := by
  let D := Real.exp (-m*u + c*H^2) * K
  have hi := (integrable_exp_neg_mul_sq hc).const_mul D
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with y hy
    have hy2 : H^2 ≤ y^2 := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and] at hy
      by_cases hl : -H < y
      · exact pow_le_pow_left₀ hH.le (le_of_not_ge (hy hl)) _
      · nlinarith [mul_nonneg (show 0 ≤ -y-H by linarith) (show 0 ≤ -y+H by linarith)]
    have hgap := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hc.le) (sub_nonneg.mpr hy2)
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ u by linarith)
    rw [norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left ((gSum_norm hs y).trans hsK) (norm_nonneg _))
    rw [gKernel_norm]
    change _ ≤ D * _
    unfold D
    rw [mul_right_comm (Real.exp _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hK.le
  · apply le_trans (setIntegral_le_integral hi ?_)
    · rw [integral_const_mul, integral_gaussian]
      unfold D
      rw [Real.exp_add]
      exact le_of_eq (by ring)
    · exact ae_of_all _ fun y => by
        change 0 ≤ D * Real.exp (-c * y ^ 2)
        unfold D
        positivity

end BH26
