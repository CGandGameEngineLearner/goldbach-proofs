import Conjectures.CenterManuscripts.FujiiOriginalFailure.MellinShift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology
namespace Fujii

private theorem continuous_symbol_on_line {a d : ℝ} (ha : 0 < a) (r : ℝ) (hd : 0 < d) :
    Continuous (fun t => mellinSymbol a r (vertical d t)) :=
  (analyticOnNhd_mellinSymbol ha r).continuousOn.comp_continuous
    (by unfold vertical; fun_prop) (fun t => by simpa [rightHalfPlane])

private theorem norm_vertical_le_linear {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ‖vertical d t‖ ≤ (1 + d) * (1 + |t|) := by
  calc
    ‖vertical d t‖ ≤ ‖(d : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = d + |t| := by simp [Real.norm_eq_abs, abs_of_pos hd]
    _ ≤ _ := by nlinarith only [mul_nonneg hd.le (abs_nonneg t)]


theorem mellinSymbol_firstMoment_integrable {a r d : ℝ} (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) :
    Integrable (fun t : ℝ => ‖vertical d t‖ * ‖mellinSymbol a r (vertical d t)‖) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
  have hn' : 2 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
  have hint : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-((n : ℝ) * r - 1))) :=
    integrable_one_add_norm (by simpa using (show 1 < (n : ℝ) * r - 1 by linarith))
  have hv : Continuous (vertical d) := by unfold vertical; fun_prop
  apply (hint.const_mul ((1 + d) * verticalConstant a d r n)).mono'
    (hv.norm.mul (continuous_symbol_on_line ha r hd).norm).aestronglyMeasurable
  refine .of_forall fun t => ?_
  change ‖‖vertical d t‖ * ‖mellinSymbol a r (vertical d t)‖‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ((1 + d) * (1 + |t|)) *
        (verticalConstant a d r n * (1 + |t|) ^ (-((n : ℝ) * r))) :=
      mul_le_mul (norm_vertical_le_linear hd t) (mellinSymbol_decay ha hd hr n t)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.norm_eq_abs, show -((n : ℝ) * r - 1) = -((n : ℝ) * r) + 1 by ring,
        Real.rpow_add_one (by positivity : 1 + |t| ≠ 0)]
      ring


def inverseKernelDerivTerm (a r d x t : ℝ) : ℂ :=
  -vertical d t * (x : ℂ) ^ (-vertical d t - 1) * mellinSymbol a r (vertical d t)

private theorem hasDerivAt_inverseIntegrand_x (a r : ℝ) {d x : ℝ}
    (hd : 0 < d) (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun y : ℝ => inverseIntegrand a r y (vertical d t))
      (inverseKernelDerivTerm a r d x t) x := by
  have hs : -vertical d t ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.neg_re, vertical_re, Complex.zero_re] at he
    linarith
  exact (hasDerivAt_ofReal_cpow_const hx.ne' hs).mul_const (mellinSymbol a r (vertical d t))

private theorem continuous_inverseKernelDerivTerm {a d x : ℝ} (ha : 0 < a) (r : ℝ)
    (hd : 0 < d) (hx : 0 < x) : Continuous (inverseKernelDerivTerm a r d x) := by
  have hv : Continuous (vertical d) := by unfold vertical; fun_prop
  have hp := (continuous_const_cpow' (ofReal_ne_zero.mpr hx.ne')).comp
    (hv.neg.sub (continuous_const (y := (1 : ℂ))))
  exact (hv.neg.mul hp).mul (continuous_symbol_on_line ha r hd)

private theorem norm_inverseKernelDerivTerm (a r d : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖inverseKernelDerivTerm a r d x t‖ =
      x ^ (-d - 1) * (‖vertical d t‖ * ‖mellinSymbol a r (vertical d t)‖) := by
  simp only [inverseKernelDerivTerm, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx,
    Complex.sub_re, Complex.neg_re, vertical_re, Complex.one_re]
  ring

private theorem norm_inverseKernelDerivTerm_le (a r : ℝ) {d b y : ℝ}
    (hd : 0 < d) (hb : 0 < b) (hby : b ≤ y) (t : ℝ) :
    ‖inverseKernelDerivTerm a r d y t‖ ≤
      b ^ (-d - 1) * (‖vertical d t‖ * ‖mellinSymbol a r (vertical d t)‖) := by
  rw [norm_inverseKernelDerivTerm a r d (hb.trans_le hby)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hb hby (by linarith))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))


theorem inverseKernelDerivTerm_integrable {a r d x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : 0 < d) (hx : 0 < x) : Integrable (inverseKernelDerivTerm a r d x) :=
  ((mellinSymbol_firstMoment_integrable ha hr hd).const_mul (x ^ (-d - 1))).mono'
    (continuous_inverseKernelDerivTerm ha r hd hx).aestronglyMeasurable
    (.of_forall fun t => (norm_inverseKernelDerivTerm a r d hx t).le)


theorem hasDerivAt_inverseKernel {a r d x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : 0 < d) (hx : 0 < x) :
    HasDerivAt (inverseKernel a r)
      ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, inverseKernelDerivTerm a r d x t) x := by
  let F (y t : ℝ) := inverseIntegrand a r y (vertical d t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F)
    (F' := inverseKernelDerivTerm a r d)
    (bound := fun t => (x / 2) ^ (-d - 1) * (‖vertical d t‖ * ‖mellinSymbol a r (vertical d t)‖))
    (Ioi_mem_nhds (half_lt_self hx))
    (by filter_upwards [Ioi_mem_nhds hx] with y hy
        exact (inverseIntegrand_verticalIntegrable ha hr hy hd).aestronglyMeasurable)
    (inverseIntegrand_verticalIntegrable ha hr hx hd)
    (continuous_inverseKernelDerivTerm ha r hd hx).aestronglyMeasurable
    (.of_forall fun t y hy => norm_inverseKernelDerivTerm_le a r hd (half_pos hx) (mem_Ioi.mp hy).le t)
    ((mellinSymbol_firstMoment_integrable ha hr hd).const_mul ((x / 2) ^ (-d - 1)))
    (.of_forall fun t y hy => hasDerivAt_inverseIntegrand_x a r hd ((half_pos hx).trans hy) t)
  have hline : HasDerivAt (mellinInv d (mellinSymbol a r))
      ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, inverseKernelDerivTerm a r d x t) x :=
    h.2.const_smul (1 / (2 * Real.pi) : ℝ)
  refine hline.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact inverseKernel_eq_line ha hr hy hd


theorem continuousOn_deriv_inverseKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ContinuousOn (deriv (inverseKernel a r)) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  let d : ℝ := 1
  have hd : 0 < d := one_pos
  have hc := continuousAt_of_dominated (μ := volume) (x₀ := x) (F := inverseKernelDerivTerm a r d)
    (bound := fun t => (x / 2) ^ (-d - 1) * (‖vertical d t‖ * ‖mellinSymbol a r (vertical d t)‖))
    (by filter_upwards [Ioi_mem_nhds hx'] with y hy
        exact (continuous_inverseKernelDerivTerm ha r hd hy).aestronglyMeasurable)
    (by filter_upwards [Ioi_mem_nhds (half_lt_self hx')] with y hy
        exact .of_forall fun t => norm_inverseKernelDerivTerm_le a r hd (half_pos hx') (mem_Ioi.mp hy).le t)
    ((mellinSymbol_firstMoment_integrable ha hr hd).const_mul ((x / 2) ^ (-d - 1)))
    (.of_forall fun t => (continuousAt_const.mul
      (continuousAt_ofReal_cpow_const x (-vertical d t - 1) (Or.inr hx'.ne'))).mul continuousAt_const)
  apply ContinuousAt.continuousWithinAt
  refine (hc.const_smul (1 / (2 * Real.pi) : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx'] with y hy
  exact (hasDerivAt_inverseKernel ha hr hd hy).deriv


theorem contDiffOn_one_inverseKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ContDiffOn ℝ 1 (inverseKernel a r) (Ioi 0) := by
  refine (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr ⟨?_, ?_⟩
  · intro x hx
    exact (hasDerivAt_inverseKernel ha hr one_pos hx).differentiableAt.differentiableWithinAt
  · exact (continuousOn_deriv_inverseKernel ha hr).congr fun _ hx => derivWithin_of_isOpen isOpen_Ioi hx


def lineDerivMass (a r d : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖vertical d t‖ * ‖mellinSymbol a r (vertical d t)‖

theorem norm_deriv_inverseKernel_le {a r d x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : 0 < d) (hx : 0 < x) :
    ‖deriv (inverseKernel a r) x‖ ≤ lineDerivMass a r d * x ^ (-d - 1) := by
  have hfac : 0 ≤ 1 / (2 * Real.pi) := by positivity
  rw [(hasDerivAt_inverseKernel ha hr hd hx).deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
  calc
    _ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖inverseKernelDerivTerm a r d x t‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hfac
    _ = _ := by
      simp_rw [norm_inverseKernelDerivTerm a r d hx]
      rw [integral_const_mul, lineDerivMass]
      ring



theorem norm_mul_deriv_inverseKernel_le {a r d x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : 0 < d) (hx : 0 < x) :
    ‖(x : ℂ) * deriv (inverseKernel a r) x‖ ≤ lineDerivMass a r d * x ^ (-d) := by
  rw [norm_mul, Complex.norm_of_nonneg hx.le]
  calc
    _ ≤ x * (lineDerivMass a r d * x ^ (-d - 1)) :=
      mul_le_mul_of_nonneg_left (norm_deriv_inverseKernel_le ha hr hd hx) hx.le
    _ = _ := by rw [Real.rpow_sub_one hx.ne']; field_simp


theorem norm_inverseKernel_add_norm_mul_deriv_le {a r d x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : 0 < d) (hx : 0 < x) :
    ‖inverseKernel a r x‖ + ‖(x : ℂ) * deriv (inverseKernel a r) x‖ ≤
      (lineMass a r d + lineDerivMass a r d) * x ^ (-d) := by
  rw [add_mul]
  exact add_le_add (norm_inverseKernel_le ha hr hx hd) (norm_mul_deriv_inverseKernel_le ha hr hd hx)

end Fujii
