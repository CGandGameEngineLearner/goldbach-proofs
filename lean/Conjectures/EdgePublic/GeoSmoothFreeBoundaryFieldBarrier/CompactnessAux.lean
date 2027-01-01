import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusFourier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorReg
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegGL
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace Compact

open EL TorusH IntReg StrictPos

/-! ### Part 1: Phase gauge invariance and radial Poincaré lemma on a ball -/

lemma energy_phase_gauge_pub {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hU : okS U) {ψ : ℂ → ℝ} (hψ_cd : ContDiff ℝ smTop ψ) :
    let U' : Field := (fun z => Complex.exp (-Complex.I * (ψ z : ℂ)) * U.1 z,
      fun z => U.2.1 z - dx ψ z, fun z => U.2.2 z - dy ψ z)
    okS U' ∧ (∀ z, ‖U'.1 z‖ = ‖U.1 z‖) ∧ (∀ z, B U' z = B U z) ∧
      energy Ω k a s q H U' = energy Ω k a s q H U := by
  intro U'
  have hU'_ok : okS U' :=
    ⟨(Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ_cd))).mul hU.1,
      hU.2.1.sub (contDiff_dx hψ_cd), hU.2.2.sub (contDiff_dy hψ_cd)⟩
  have hB_eq : ∀ z, B U' z = B U z := fun z => by
    have h1 := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.sub ((contDiff_dy hψ_cd).differentiable smTop_ne_zero z).hasFDerivAt
    have h2 := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.sub ((contDiff_dx hψ_cd).differentiable smTop_ne_zero z).hasFDerivAt
    dsimp [B, U']
    rw [show dx (fun w => U.2.2 w - dy ψ w) z = fderiv ℝ (U.2.2 - dy ψ) z 1 from dx_eq_fderiv h1.differentiableAt,
        h1.fderiv, sub_apply, ← dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z),
        ← dx_eq_fderiv ((contDiff_dy hψ_cd).differentiable smTop_ne_zero z),
        show dy (fun w => U.2.1 w - dx ψ w) z = fderiv ℝ (U.2.1 - dx ψ) z Complex.I from dy_eq_fderiv h2.differentiableAt,
        h2.fderiv, sub_apply, ← dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv ((contDiff_dx hψ_cd).differentiable smTop_ne_zero z),
        IntProj.dx_dy_comm hψ_cd z]; ring
  have hn_e : ∀ z, ‖Complex.exp (-Complex.I * (ψ z : ℂ))‖ = 1 := fun z => by
    rw [show -Complex.I * (ψ z : ℂ) = (-ψ z : ℝ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnorm_eq : ∀ z, ‖U'.1 z‖ = ‖U.1 z‖ := fun z => by
    dsimp [U']; rw [norm_mul, hn_e z, one_mul]
  have hE_eq : energy Ω k a s q H U' = energy Ω k a s q H U := by
    refine setIntegral_congr_fun hΩ.1.measurableSet fun z _ => ?_
    let e : ℂ → ℂ := fun w => Complex.exp (-Complex.I * (ψ w : ℂ))
    have hψ_d : HasFDerivAt ψ (fderiv ℝ ψ z) z := (hψ_cd.differentiable smTop_ne_zero z).hasFDerivAt
    have he_fd : HasFDerivAt e (e z • ((-Complex.I) • (Complex.ofRealCLM.comp (fderiv ℝ ψ z)))) z := by
      have h1 : HasFDerivAt (fun w : ℂ => (-Complex.I) * (ψ w : ℂ))
          ((-Complex.I) • (Complex.ofRealCLM.comp (fderiv ℝ ψ z))) z :=
        (Complex.ofRealCLM.hasFDerivAt.comp z hψ_d).const_mul (-Complex.I)
      have h2 := (Complex.hasDerivAt_exp (-Complex.I * (ψ z : ℂ))).hasFDerivAt.restrictScalars ℝ
      refine (h2.comp z h1).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      dsimp [e]; ring
    have hU1_d : HasFDerivAt U.1 (fderiv ℝ U.1 z) z := (hU.1.differentiable smTop_ne_zero z).hasFDerivAt
    have hmul_fd := he_fd.mul hU1_d
    have hcx : covX U' z = e z * covX U z := by
      dsimp [covX, U']
      rw [show deriv (fun t : ℝ => Complex.exp (-Complex.I * (ψ (z + (t : ℂ)) : ℂ)) * U.1 (z + (t : ℂ))) 0 =
            fderiv ℝ (e * U.1) z 1 from deriv_x_eq_fderiv hmul_fd.differentiableAt,
          hmul_fd.fderiv, deriv_x_eq_fderiv hU1_d.differentiableAt]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, ← dx_eq_fderiv hψ_d.differentiableAt]
      dsimp [e]; push_cast; ring
    have hcy : covY U' z = e z * covY U z := by
      dsimp [covY, U']
      rw [show deriv (fun t : ℝ => Complex.exp (-Complex.I * (ψ (z + Complex.I * (t : ℂ)) : ℂ)) * U.1 (z + Complex.I * (t : ℂ))) 0 =
            fderiv ℝ (e * U.1) z Complex.I from deriv_y_eq_fderiv hmul_fd.differentiableAt,
          hmul_fd.fderiv, deriv_y_eq_fderiv hU1_d.differentiableAt]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, ← dy_eq_fderiv hψ_d.differentiableAt]
      dsimp [e]; push_cast; ring
    dsimp [dens]; rw [hcx, hcy, norm_mul, norm_mul, hn_e z, one_mul, one_mul, hB_eq z, hnorm_eq z]
  exact ⟨hU'_ok, hnorm_eq, hB_eq, hE_eq⟩

private lemma radial_ftc_pub (z₀ z : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) :
    ∫ t in Set.Ioc (0 : ℝ) 1, (f (z₀ + (t : ℂ) * (z - z₀)) +
      t * ((z - z₀).re * dx f (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy f (z₀ + (t : ℂ) * (z - z₀)))) = f z := by
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u * f (z₀ + (u : ℂ) * (z - z₀)))
      (f (z₀ + (t : ℂ) * (z - z₀)) +
        t * ((z - z₀).re * dx f (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy f (z₀ + (t : ℂ) * (z - z₀)))) t :=
    fun t _ => by
      have hlin : HasDerivAt (fun u : ℝ => z₀ + (u : ℂ) * (z - z₀)) (z - z₀) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - z₀)).const_add z₀
      have hfd := (hf.differentiable smTop_ne_zero (z₀ + (t : ℂ) * (z - z₀))).hasFDerivAt.comp_hasDerivAt t hlin
      have hdec : fderiv ℝ f (z₀ + (t : ℂ) * (z - z₀)) (z - z₀) =
          (z - z₀).re * dx f (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy f (z₀ + (t : ℂ) * (z - z₀)) := by
        let w : ℂ := z₀ + (t : ℂ) * (z - z₀)
        have hv : z - z₀ = (z - z₀).re • (1 : ℂ) + (z - z₀).im • Complex.I := by apply Complex.ext <;> simp
        change fderiv ℝ f w (z - z₀) = _
        calc fderiv ℝ f w (z - z₀)
            = fderiv ℝ f w ((z - z₀).re • (1 : ℂ) + (z - z₀).im • Complex.I) := congrArg _ hv
          _ = (z - z₀).re * fderiv ℝ f w 1 + (z - z₀).im * fderiv ℝ f w Complex.I := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          _ = (z - z₀).re * dx f w + (z - z₀).im * dy f w := by
              rw [← dx_eq_fderiv (hf.differentiable smTop_ne_zero w),
                  ← dy_eq_fderiv (hf.differentiable smTop_ne_zero w)]
      exact ((hasDerivAt_id t).mul (hfd.congr_deriv hdec)).congr_deriv (by simp [id_eq])
  have hc_seg : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ => f (z₀ + (t : ℂ) * (z - z₀)) +
      t * ((z - z₀).re * dx f (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy f (z₀ + (t : ℂ) * (z - z₀)))) :=
    (hf.continuous.comp hc_seg).add (continuous_id.mul
      ((continuous_const.mul ((contDiff_dx hf).continuous.comp hc_seg)).add
        (continuous_const.mul ((contDiff_dy hf).continuous.comp hc_seg))))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)

/-- Smooth radial Poincaré primitive on `ball z₀ R`: if `(W₁, W₂)` is globally `C^∞` and
    curl-free on `ball z₀ R`, there is a globally `C^∞` `ψ` with `∇ψ = (W₁, W₂)` on `ball z₀ R`. -/
lemma radial_poincare_ball (z₀ : ℂ) {R : ℝ} {W₁ W₂ : ℂ → ℝ}
    (hW1 : ContDiff ℝ smTop W₁) (hW2 : ContDiff ℝ smTop W₂)
    (hcurl : ∀ z ∈ Metric.ball z₀ R, dx W₂ z - dy W₁ z = 0) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ smTop ψ ∧
      ∀ z ∈ Metric.ball z₀ R, dx ψ z = W₁ z ∧ dy ψ z = W₂ z := by
  let F₁ : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) * W₁ (z₀ + (t : ℂ) * (z - z₀))
  let F₂ : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) * W₂ (z₀ + (t : ℂ) * (z - z₀))
  let ψ : ℂ → ℝ := fun z => (z - z₀).re * F₁ z + (z - z₀).im * F₂ z
  obtain ⟨hF1_cd, hF1_x, hF1_y⟩ := radial_int_smooth_deriv z₀ (g := fun _ => (1 : ℝ)) continuousOn_const hW1
  obtain ⟨hF2_cd, hF2_x, hF2_y⟩ := radial_int_smooth_deriv z₀ (g := fun _ => (1 : ℝ)) continuousOn_const hW2
  have hψ_cd : ContDiff ℝ smTop ψ :=
    ((Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul hF1_cd).add
    ((Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul hF2_cd)
  refine ⟨ψ, hψ_cd, fun z hz => ?_⟩
  have hseg_mem : ∀ t ∈ Set.Ioc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ Metric.ball z₀ R := fun t ht => by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
  have hd_re : HasFDerivAt (fun w : ℂ => (w - z₀).re) Complex.reCLM z := (Complex.reCLM.hasFDerivAt (x := z)).sub_const z₀.re
  have hd_im : HasFDerivAt (fun w : ℂ => (w - z₀).im) Complex.imCLM z := (Complex.imCLM.hasFDerivAt (x := z)).sub_const z₀.im
  have h1 := (hd_re.mul (hF1_cd.differentiable smTop_ne_zero z).hasFDerivAt).add
    (hd_im.mul (hF2_cd.differentiable smTop_ne_zero z).hasFDerivAt)
  have hc_seg : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hint : ∀ {g : ℝ → ℝ} {f : ℂ → ℝ}, Continuous g → Continuous f →
      Integrable (fun t : ℝ => g t * f (z₀ + (t : ℂ) * (z - z₀))) (volume.restrict (Set.Ioc 0 1)) :=
    fun hg hf => ((hg.mul (hf.comp hc_seg)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  constructor
  · rw [show dx ψ z = fderiv ℝ (((fun w : ℂ => (w - z₀).re) * F₁) + (fun w : ℂ => (w - z₀).im) * F₂) z 1 from
          dx_eq_fderiv h1.differentiableAt, h1.fderiv]
    change (z - z₀).re * fderiv ℝ F₁ z 1 + F₁ z * 1 + ((z - z₀).im * fderiv ℝ F₂ z 1 + F₂ z * 0) = W₁ z
    rw [← dx_eq_fderiv (hF1_cd.differentiable smTop_ne_zero z),
        ← dx_eq_fderiv (hF2_cd.differentiable smTop_ne_zero z), hF1_x z, hF2_x z]
    have hi1 := hint (g := fun _ => (1 : ℝ)) continuous_const hW1.continuous
    have hi2 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dx hW1).continuous
    have hi3 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dx hW2).continuous
    have hL : F₁ z + (z - z₀).re * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dx W₁ (z₀ + (t : ℂ) * (z - z₀))) +
        (z - z₀).im * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dx W₂ (z₀ + (t : ℂ) * (z - z₀))) =
        ∫ t in Set.Ioc (0 : ℝ) 1, (W₁ (z₀ + (t : ℂ) * (z - z₀)) +
          t * ((z - z₀).re * dx W₁ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy W₁ (z₀ + (t : ℂ) * (z - z₀)))) := by
      dsimp only [F₁]
      rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (f := fun t : ℝ => (1 : ℝ) * W₁ (z₀ + (t : ℂ) * (z - z₀)))
              (g := fun t : ℝ => (z - z₀).re * (t * 1 * dx W₁ (z₀ + (t : ℂ) * (z - z₀)))) hi1 (hi2.const_mul (z - z₀).re),
          ← integral_add (f := fun t : ℝ => (1 : ℝ) * W₁ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).re * (t * 1 * dx W₁ (z₀ + (t : ℂ) * (z - z₀))))
              (g := fun t : ℝ => (z - z₀).im * (t * 1 * dx W₂ (z₀ + (t : ℂ) * (z - z₀)))) (hi1.add (hi2.const_mul (z - z₀).re)) (hi3.const_mul (z - z₀).im)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hc := sub_eq_zero.mp (hcurl _ (hseg_mem t ht))
      rw [hc]; ring
    linarith only [hL, radial_ftc_pub z₀ z hW1]
  · rw [show dy ψ z = fderiv ℝ (((fun w : ℂ => (w - z₀).re) * F₁) + (fun w : ℂ => (w - z₀).im) * F₂) z Complex.I from
          dy_eq_fderiv h1.differentiableAt, h1.fderiv]
    change (z - z₀).re * fderiv ℝ F₁ z Complex.I + F₁ z * 0 + ((z - z₀).im * fderiv ℝ F₂ z Complex.I + F₂ z * 1) = W₂ z
    rw [← dy_eq_fderiv (hF1_cd.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv (hF2_cd.differentiable smTop_ne_zero z), hF1_y z, hF2_y z]
    have hi1 := hint (g := fun _ => (1 : ℝ)) continuous_const hW2.continuous
    have hi2 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dy hW1).continuous
    have hi3 := hint (g := fun t => t * 1) (continuous_id.mul continuous_const) (contDiff_dy hW2).continuous
    have hL : F₂ z + (z - z₀).re * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dy W₁ (z₀ + (t : ℂ) * (z - z₀))) +
        (z - z₀).im * (∫ t in Set.Ioc (0 : ℝ) 1, (t * 1) * dy W₂ (z₀ + (t : ℂ) * (z - z₀))) =
        ∫ t in Set.Ioc (0 : ℝ) 1, (W₂ (z₀ + (t : ℂ) * (z - z₀)) +
          t * ((z - z₀).re * dx W₂ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).im * dy W₂ (z₀ + (t : ℂ) * (z - z₀)))) := by
      dsimp only [F₂]
      rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (f := fun t : ℝ => (1 : ℝ) * W₂ (z₀ + (t : ℂ) * (z - z₀)))
              (g := fun t : ℝ => (z - z₀).re * (t * 1 * dy W₁ (z₀ + (t : ℂ) * (z - z₀)))) hi1 (hi2.const_mul (z - z₀).re),
          ← integral_add (f := fun t : ℝ => (1 : ℝ) * W₂ (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀).re * (t * 1 * dy W₁ (z₀ + (t : ℂ) * (z - z₀))))
              (g := fun t : ℝ => (z - z₀).im * (t * 1 * dy W₂ (z₀ + (t : ℂ) * (z - z₀)))) (hi1.add (hi2.const_mul (z - z₀).re)) (hi3.const_mul (z - z₀).im)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hc := sub_eq_zero.mp (hcurl _ (hseg_mem t ht))
      rw [← hc]; ring
    linarith only [hL, radial_ftc_pub z₀ z hW2]

/-! ### Part 2: Quantitative approximate Euler–Lagrange bounds for near-minimizers -/

private lemma approx_el_A_pt {k a s q H : ℂ → ℝ} {U : Field} {M_P t : ℝ} {α₁ α₂ : ℂ → ℝ} {z : ℂ}
    (hU : okS U) (hα1 : ContDiff ℝ smTop α₁) (hα2 : ContDiff ℝ smTop α₂)
    (ha_pos : 0 < a z) (hk_nn : 0 ≤ k z) (hP_bd : ‖U.1 z‖ ≤ M_P) :
    let Ut : Field := (U.1, fun w => U.2.1 w + t * α₁ w, fun w => U.2.2 w + t * α₂ w)
    dens k a s q H Ut z - dens k a s q H U z ≤
      t * (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * α₁ z -
        k z * (starRingEnd ℂ (U.1 z) * covY U z).im * α₂ z -
        Yfield a H U z * (dy α₁ z - dx α₂ z)) +
      (t ^ 2 / 2) * (k z * M_P ^ 2 * (α₁ z ^ 2 + α₂ z ^ 2) + a z * (dx α₂ z - dy α₁ z) ^ 2) := by
  intro Ut
  have hcx : covX Ut z = covX U z - Complex.I * (t * α₁ z : ℝ) * U.1 z := by dsimp [covX, Ut]; push_cast; ring
  have hcy : covY Ut z = covY U z - Complex.I * (t * α₂ z : ℝ) * U.1 z := by dsimp [covY, Ut]; push_cast; ring
  have hBt : B Ut z = B U z + t * (dx α₂ z - dy α₁ z) := by
    dsimp [B, Ut]
    rw [show dx (fun w => U.2.2 w + t * α₂ w) z = dx U.2.2 z + t * dx α₂ z by
          have h := (hU.2.2.differentiable smTop_ne_zero z).hasFDerivAt.add ((hα2.differentiable smTop_ne_zero z).hasFDerivAt.const_mul t)
          have heq : (fun w => U.2.2 w + t * α₂ w) = U.2.2 + fun y => t * α₂ y := rfl
          rw [heq, dx_eq_fderiv h.differentiableAt, h.fderiv]
          simp [← dx_eq_fderiv (hU.2.2.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hα2.differentiable smTop_ne_zero z)],
        show dy (fun w => U.2.1 w + t * α₁ w) z = dy U.2.1 z + t * dy α₁ z by
          have h := (hU.2.1.differentiable smTop_ne_zero z).hasFDerivAt.add ((hα1.differentiable smTop_ne_zero z).hasFDerivAt.const_mul t)
          have heq : (fun w => U.2.1 w + t * α₁ w) = U.2.1 + fun y => t * α₁ y := rfl
          rw [heq, dy_eq_fderiv h.differentiableAt, h.fderiv]
          simp [← dy_eq_fderiv (hU.2.1.differentiable smTop_ne_zero z), ← dy_eq_fderiv (hα1.differentiable smTop_ne_zero z)]]
    ring
  have hns : ∀ (w p : ℂ) (r : ℝ),
      ‖w - Complex.I * (r : ℂ) * p‖ ^ 2 = ‖w‖ ^ 2 - 2 * r * (starRingEnd ℂ p * w).im + r ^ 2 * ‖p‖ ^ 2 := fun w p r => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  have hP2 : ‖U.1 z‖ ^ 2 ≤ M_P ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP_bd 2
  dsimp [dens, Yfield, Ut]; rw [hcx, hcy, hBt, hns (covX U z) (U.1 z) (t * α₁ z), hns (covY U z) (U.1 z) (t * α₂ z)]
  have halg : (k z * (‖covX U z‖ ^ 2 - 2 * (t * α₁ z) * (starRingEnd ℂ (U.1 z) * covX U z).im + (t * α₁ z) ^ 2 * ‖U.1 z‖ ^ 2 +
        (‖covY U z‖ ^ 2 - 2 * (t * α₂ z) * (starRingEnd ℂ (U.1 z) * covY U z).im + (t * α₂ z) ^ 2 * ‖U.1 z‖ ^ 2)) +
      (a z * (B U z + t * (dx α₂ z - dy α₁ z)) - H z) ^ 2 / a z + s z / 4 * (q z - ‖U.1 z‖ ^ 2) ^ 2) / 2 -
    (k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) + (a z * B U z - H z) ^ 2 / a z + s z / 4 * (q z - ‖U.1 z‖ ^ 2) ^ 2) / 2 =
    t * (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * α₁ z - k z * (starRingEnd ℂ (U.1 z) * covY U z).im * α₂ z -
      (a z * B U z - H z) * (dy α₁ z - dx α₂ z)) +
    (t ^ 2 / 2) * (k z * ‖U.1 z‖ ^ 2 * (α₁ z ^ 2 + α₂ z ^ 2) + a z * (dx α₂ z - dy α₁ z) ^ 2) := by
    field_simp [ha_pos.ne']; ring
  rw [halg]
  have h1 : k z * ‖U.1 z‖ ^ 2 * (α₁ z ^ 2 + α₂ z ^ 2) ≤ k z * M_P ^ 2 * (α₁ z ^ 2 + α₂ z ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 hk_nn) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_right h1 (a z * (dx α₂ z - dy α₁ z) ^ 2)) (by positivity : 0 ≤ t ^ 2 / 2)
  linarith only [h2]

private lemma contOn_dens {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {W : Field}
    (hc : CoeffsOk Ω k a s q H) (hW : okS W) :
    ContinuousOn (dens k a s q H W) (closure Ω) := by
  have h1 : ContinuousOn (fun z => k z * (‖covX W z‖ ^ 2 + ‖covY W z‖ ^ 2)) (closure Ω) :=
    (hc.1.continuous.mul (((contDiff_covX hW).continuous.norm.pow 2).add
      ((contDiff_covY hW).continuous.norm.pow 2))).continuousOn
  have h2 : ContinuousOn (fun z => (a z * B W z - H z) ^ 2 / a z) (closure Ω) :=
    (((hc.2.1.continuous.mul (contDiff_B hW).continuous).sub hc.2.2.2.2.1.continuous).pow 2).continuousOn.div
      hc.2.1.continuous.continuousOn fun z hz => (hc.2.2.2.2.2 z hz).2.1.ne'
  have h3 : ContinuousOn (fun z => s z / 4 * (q z - ‖W.1 z‖ ^ 2) ^ 2) (closure Ω) :=
    ((hc.2.2.1.continuous.div_const 4).mul
      ((hc.2.2.2.1.continuous.sub (hW.1.continuous.norm.pow 2)).pow 2)).continuousOn
  exact ((h1.add h2).add h3).div_const 2

/-- Exact quadratic variation in `A`: if `energy U ≤ energy U_* + η` and `‖U.1‖ ≤ M_P`,
    then `|dE_A(U; α₁, α₂)| ≤ √(2 η Q_bound)`. -/
lemma approx_el_A_bound {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U_star U : Field} {η M_P : ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W)
    (_hη_nn : 0 ≤ η) (hE : energy Ω k a s q H U ≤ energy Ω k a s q H U_star + η)
    (hP_bd : ∀ z ∈ Ω, ‖U.1 z‖ ≤ M_P)
    {α₁ α₂ : ℂ → ℝ} (hα1 : ContDiff ℝ smTop α₁) (hα2 : ContDiff ℝ smTop α₂) :
    let dEA : ℝ := ∫ z in Ω, (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * α₁ z -
      k z * (starRingEnd ℂ (U.1 z) * covY U z).im * α₂ z -
      Yfield a H U z * (dy α₁ z - dx α₂ z))
    let QA : ℝ := ∫ z in Ω, (k z * M_P ^ 2 * (α₁ z ^ 2 + α₂ z ^ 2) +
      a z * (dx α₂ z - dy α₁ z) ^ 2)
    |dEA| ≤ Real.sqrt (2 * η * QA) := by
  intro dEA QA
  have hQ_nn : 0 ≤ QA := setIntegral_nonneg hΩ.1.measurableSet fun z hz => by
    have hk := (hc.2.2.2.2.2 z (subset_closure hz)).1.le
    have ha := (hc.2.2.2.2.2 z (subset_closure hz)).2.1.le
    positivity
  have hquad_ge : ∀ t : ℝ, 0 ≤ η + t * dEA + (t ^ 2 / 2) * QA := fun t => by
    let Ut : Field := (U.1, fun z => U.2.1 z + t * α₁ z, fun z => U.2.2 z + t * α₂ z)
    have hUt_ok : okS Ut := ⟨hU.1, hU.2.1.add (contDiff_const.mul hα1), hU.2.2.add (contDiff_const.mul hα2)⟩
    have hdiff_nn : 0 ≤ energy Ω k a s q H Ut - energy Ω k a s q H U + η := by
      linarith only [hmin Ut hUt_ok, hE]
    have hpt : ∀ z ∈ Ω, dens k a s q H Ut z - dens k a s q H U z ≤
        t * (-k z * (starRingEnd ℂ (U.1 z) * covX U z).im * α₁ z -
          k z * (starRingEnd ℂ (U.1 z) * covY U z).im * α₂ z -
          Yfield a H U z * (dy α₁ z - dx α₂ z)) +
        (t ^ 2 / 2) * (k z * M_P ^ 2 * (α₁ z ^ 2 + α₂ z ^ 2) + a z * (dx α₂ z - dy α₁ z) ^ 2) := fun z hz =>
      approx_el_A_pt hU hα1 hα2 (hc.2.2.2.2.2 z (subset_closure hz)).2.1 (hc.2.2.2.2.2 z (subset_closure hz)).1.le (hP_bd z hz)
    have hi_Ut := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens hc hUt_ok)
    have hi_U := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens hc hU)
    have hi_dE : IntegrableOn (fun z => -k z * (starRingEnd ℂ (U.1 z) * covX U z).im * α₁ z -
        k z * (starRingEnd ℂ (U.1 z) * covY U z).im * α₂ z - Yfield a H U z * (dy α₁ z - dx α₂ z)) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((((hc.1.continuous.neg.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hU.1.continuous).mul (contDiff_covX hU).continuous))).mul hα1.continuous).sub
        ((hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hU.1.continuous).mul (contDiff_covY hU).continuous))).mul hα2.continuous)).sub
        ((contDiff_Yfield hc hU).continuous.mul ((contDiff_dy hα1).continuous.sub (contDiff_dx hα2).continuous))).continuousOn
    have hi_Q : IntegrableOn (fun z => k z * M_P ^ 2 * (α₁ z ^ 2 + α₂ z ^ 2) + a z * (dx α₂ z - dy α₁ z) ^ 2) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 (((hc.1.continuous.mul continuous_const).mul ((hα1.continuous.pow 2).add (hα2.continuous.pow 2))).add
        (hc.2.1.continuous.mul (((contDiff_dx hα2).continuous.sub (contDiff_dy hα1).continuous).pow 2))).continuousOn
    have hle : energy Ω k a s q H Ut - energy Ω k a s q H U ≤ t * dEA + (t ^ 2 / 2) * QA := by
      unfold energy
      rw [← integral_sub hi_Ut hi_U, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi_dE.const_mul t) (hi_Q.const_mul (t ^ 2 / 2))]
      exact setIntegral_mono_on (hi_Ut.sub hi_U) ((hi_dE.const_mul t).add (hi_Q.const_mul (t ^ 2 / 2))) hΩ.1.measurableSet hpt
    linarith only [hdiff_nn, hle]
  by_cases hQ0 : QA = 0
  · have h0 : ∀ t : ℝ, 0 ≤ η + t * dEA := fun t => by have := hquad_ge t; rw [hQ0] at this; linarith
    have hd0 : dEA = 0 := by
      by_contra hne
      have := h0 (-(η + 1) / dEA)
      rw [div_mul_cancel₀ _ hne] at this; linarith
    rw [hd0, hQ0]; simp
  · have hQp : 0 < QA := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
    have hdisc := hquad_ge (-dEA / QA)
    have hsq : dEA ^ 2 ≤ 2 * η * QA := by
      have hmul := mul_le_mul_of_nonneg_left hdisc (by positivity : 0 ≤ 2 * QA)
      have heq : 2 * QA * (η + (-dEA / QA) * dEA + ((-dEA / QA) ^ 2 / 2) * QA) = 2 * η * QA - dEA ^ 2 := by
        field_simp [hQp.ne']; ring
      linarith only [hmul, heq]
    exact (Real.sqrt_sq_eq_abs dEA).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Explicit uniform version of `approx_el_P_bound` where `C_Q` depends ONLY on
    `Ω, k, s, q, M_P, C_A, Q` (completely independent of `U` and `η`)! -/
lemma approx_el_P_bound_unif {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {U_star U : Field}
    {η M_P C_A k_hi s_hi q_hi MQ MdQ : ℝ}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hU : okS U)
    (hmin : ∀ W, okS W → energy Ω k a s q H U_star ≤ energy Ω k a s q H W)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1) (hE : energy Ω k a s q H U ≤ energy Ω k a s q H U_star + η)
    (hP_bd : ∀ z ∈ Ω, ‖U.1 z‖ ≤ M_P) (hMP_nn : 0 ≤ M_P)
    (hk_hi : ∀ z ∈ closure Ω, k z ≤ k_hi) (hs_hi : ∀ z ∈ closure Ω, s z ≤ s_hi)
    (hq_hi : ∀ z ∈ closure Ω, |q z| ≤ q_hi)
    (hkh_nn : 0 ≤ k_hi) (hsh_nn : 0 ≤ s_hi) (hqh_nn : 0 ≤ q_hi) (hCA_nn : 0 ≤ C_A)
    {Q : ℂ → ℂ} (hQ : ContDiff ℝ smTop Q)
    (hMQ : ∀ z ∈ Ω, ‖Q z‖ ≤ MQ) (hMQ_nn : 0 ≤ MQ)
    (hMdQ : ∀ z ∈ Ω, ‖deriv (fun t : ℝ => Q (z + (t : ℂ))) 0‖ ^ 2 +
      ‖deriv (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) 0‖ ^ 2 ≤ MdQ) (hMdQ_nn : 0 ≤ MdQ)
    (hA_bd : ∫ z in Ω, (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2 ≤ C_A) :
    let C_Q : ℝ := k_hi * (MdQ * (volume Ω).toReal + C_A) +
      s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2 * (volume Ω).toReal
    |∫ z in Ω, (k z * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
        (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
      s z / 2 * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re)| ≤ (1 + C_Q) * Real.sqrt η := by
  intro C_Q
  let dEP : ℝ := ∫ z in Ω, (k z * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
      (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
    s z / 2 * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re)
  have hCQ_nn : 0 ≤ C_Q := by dsimp [C_Q]; positivity
  have hvar : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ η + t * dEP + t ^ 2 * C_Q := fun t ht => by
    let Ut : Field := (fun z => U.1 z + (t : ℂ) * Q z, U.2.1, U.2.2)
    have hUt_ok : okS Ut := ⟨hU.1.add (contDiff_const.mul hQ), hU.2.1, hU.2.2⟩
    have hdiff_nn : 0 ≤ energy Ω k a s q H Ut - energy Ω k a s q H U + η := by
      linarith only [hmin Ut hUt_ok, hE]
    have hpt : ∀ z ∈ Ω, dens k a s q H Ut z - dens k a s q H U z ≤
        t * (k z * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
              (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
            s z / 2 * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re) +
        t ^ 2 * (k z * (MdQ + (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2) +
          s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2) := fun z hz => by
      have hk_nn := (hc.2.2.2.2.2 z (subset_closure hz)).1.le
      have hs_nn := (hc.2.2.2.2.2 z (subset_closure hz)).2.2.1.le
      have hcx : covX Ut z = covX U z + (t : ℂ) * covX (Q, U.2.1, U.2.2) z := by
        dsimp [covX, Ut]
        have hd1 : DifferentiableAt ℝ (fun r : ℝ => U.1 (z + (r : ℂ))) 0 :=
          DifferentiableAt.comp (g := U.1) (f := fun r : ℝ => z + (r : ℂ)) 0
            (by simpa only [Complex.ofReal_zero, add_zero] using hU.1.differentiable smTop_ne_zero z)
            ((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).const_add z)
        have hd2 : DifferentiableAt ℝ (fun r : ℝ => Q (z + (r : ℂ))) 0 :=
          DifferentiableAt.comp (g := Q) (f := fun r : ℝ => z + (r : ℂ)) 0
            (by simpa only [Complex.ofReal_zero, add_zero] using hQ.differentiable smTop_ne_zero z)
            ((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).const_add z)
        rw [show deriv (fun r : ℝ => U.1 (z + (r : ℂ)) + (t : ℂ) * Q (z + (r : ℂ))) 0 =
              deriv (fun r : ℝ => U.1 (z + (r : ℂ))) 0 + (t : ℂ) * deriv (fun r : ℝ => Q (z + (r : ℂ))) 0 by
            have := deriv_add hd1 (hd2.const_mul (t : ℂ)); rw [deriv_const_mul (t : ℂ) hd2] at this; exact this]
        ring
      have hcy : covY Ut z = covY U z + (t : ℂ) * covY (Q, U.2.1, U.2.2) z := by
        dsimp [covY, Ut]
        have hd1 : DifferentiableAt ℝ (fun r : ℝ => U.1 (z + Complex.I * (r : ℂ))) 0 :=
          DifferentiableAt.comp (g := U.1) (f := fun r : ℝ => z + Complex.I * (r : ℂ)) 0
            (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hU.1.differentiable smTop_ne_zero z)
            (((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).const_mul Complex.I).const_add z)
        have hd2 : DifferentiableAt ℝ (fun r : ℝ => Q (z + Complex.I * (r : ℂ))) 0 :=
          DifferentiableAt.comp (g := Q) (f := fun r : ℝ => z + Complex.I * (r : ℂ)) 0
            (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hQ.differentiable smTop_ne_zero z)
            (((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).const_mul Complex.I).const_add z)
        rw [show deriv (fun r : ℝ => U.1 (z + Complex.I * (r : ℂ)) + (t : ℂ) * Q (z + Complex.I * (r : ℂ))) 0 =
              deriv (fun r : ℝ => U.1 (z + Complex.I * (r : ℂ))) 0 + (t : ℂ) * deriv (fun r : ℝ => Q (z + Complex.I * (r : ℂ))) 0 by
            have := deriv_add hd1 (hd2.const_mul (t : ℂ)); rw [deriv_const_mul (t : ℂ) hd2] at this; exact this]
        ring
      have hns_add : ∀ (u v : ℂ), ‖u + (t : ℂ) * v‖ ^ 2 =
          ‖u‖ ^ 2 + 2 * t * (u * starRingEnd ℂ v).re + t ^ 2 * ‖v‖ ^ 2 := fun u v => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
      have hgrad_bd : ‖covX (Q, U.2.1, U.2.2) z‖ ^ 2 + ‖covY (Q, U.2.1, U.2.2) z‖ ^ 2 ≤
          2 * (MdQ + (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2) := by
        have h1 : ‖covX (Q, U.2.1, U.2.2) z‖ ^ 2 ≤
            2 * ‖deriv (fun r : ℝ => Q (z + (r : ℂ))) 0‖ ^ 2 + 2 * (U.2.1 z ^ 2 * ‖Q z‖ ^ 2) := by
          dsimp [covX]
          have ht := norm_sub_le (deriv (fun r : ℝ => Q (z + (r : ℂ))) 0) (Complex.I * (U.2.1 z : ℂ) * Q z)
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at ht
          nlinarith [norm_nonneg (deriv (fun r : ℝ => Q (z + (r : ℂ))) 0 - Complex.I * (U.2.1 z : ℂ) * Q z),
            norm_nonneg (deriv (fun r : ℝ => Q (z + (r : ℂ))) 0), abs_nonneg (U.2.1 z), norm_nonneg (Q z),
            sq_abs (U.2.1 z), sq_nonneg (‖deriv (fun r : ℝ => Q (z + (r : ℂ))) 0‖ - |U.2.1 z| * ‖Q z‖)]
        have h2 : ‖covY (Q, U.2.1, U.2.2) z‖ ^ 2 ≤
            2 * ‖deriv (fun r : ℝ => Q (z + Complex.I * (r : ℂ))) 0‖ ^ 2 + 2 * (U.2.2 z ^ 2 * ‖Q z‖ ^ 2) := by
          dsimp [covY]
          have ht := norm_sub_le (deriv (fun r : ℝ => Q (z + Complex.I * (r : ℂ))) 0) (Complex.I * (U.2.2 z : ℂ) * Q z)
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at ht
          nlinarith [norm_nonneg (deriv (fun r : ℝ => Q (z + Complex.I * (r : ℂ))) 0 - Complex.I * (U.2.2 z : ℂ) * Q z),
            norm_nonneg (deriv (fun r : ℝ => Q (z + Complex.I * (r : ℂ))) 0), abs_nonneg (U.2.2 z), norm_nonneg (Q z),
            sq_abs (U.2.2 z), sq_nonneg (‖deriv (fun r : ℝ => Q (z + Complex.I * (r : ℂ))) 0‖ - |U.2.2 z| * ‖Q z‖)]
        linarith only [h1, h2, hMdQ z hz]
      have hpot_bd : (q z - ‖U.1 z + (t : ℂ) * Q z‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2 +
          4 * t * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re ≤
          t ^ 2 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2 := by
        let α := 2 * (U.1 z * starRingEnd ℂ (Q z)).re
        let β := ‖Q z‖ ^ 2
        have hnsP := hns_add (U.1 z) (Q z)
        have hα_bd : |α| ≤ 2 * (M_P + MQ) * MQ := by
          dsimp [α]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |(U.1 z * starRingEnd ℂ (Q z)).re| ≤ 2 * ‖U.1 z * starRingEnd ℂ (Q z)‖ :=
                mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
            _ = 2 * (‖U.1 z‖ * ‖Q z‖) := by rw [norm_mul, Complex.norm_conj]
            _ ≤ 2 * ((M_P + MQ) * MQ) := mul_le_mul_of_nonneg_left
                (mul_le_mul (by linarith [hP_bd z hz]) (hMQ z hz) (norm_nonneg _) (by linarith)) (by norm_num)
            _ = 2 * (M_P + MQ) * MQ := by ring
        have hβ_bd : β ≤ MQ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMQ z hz) 2
        have hq_bd : |q z - ‖U.1 z‖ ^ 2| ≤ q_hi + M_P ^ 2 :=
          (abs_sub _ _).trans (add_le_add (hq_hi z (subset_closure hz))
            (by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hP_bd z hz) 2))
        have halg : (q z - (‖U.1 z‖ ^ 2 + t * α + t ^ 2 * β)) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2 +
            2 * t * (q z - ‖U.1 z‖ ^ 2) * α =
            t ^ 2 * (α ^ 2 - 2 * (q z - ‖U.1 z‖ ^ 2) * β + 2 * t * α * β + t ^ 2 * β ^ 2) := by ring
        rw [hnsP]
        have hrew : (q z - (‖U.1 z‖ ^ 2 + 2 * t * (U.1 z * starRingEnd ℂ (Q z)).re + t ^ 2 * ‖Q z‖ ^ 2)) ^ 2 -
            (q z - ‖U.1 z‖ ^ 2) ^ 2 + 4 * t * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re =
            t ^ 2 * (α ^ 2 - 2 * (q z - ‖U.1 z‖ ^ 2) * β + 2 * t * α * β + t ^ 2 * β ^ 2) := by
          dsimp [α, β]; ring
        rw [hrew]
        have hα2 : α ^ 2 ≤ 4 * (M_P + MQ) ^ 2 * MQ ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg α) hα_bd 2; rw [sq_abs] at this; linarith
        have ht1 : -2 * (q z - ‖U.1 z‖ ^ 2) * β ≤ 2 * (q_hi + M_P ^ 2) * MQ ^ 2 := by
          have hneg : -(q z - ‖U.1 z‖ ^ 2) ≤ q_hi + M_P ^ 2 := (neg_le_abs _).trans hq_bd
          nlinarith only [hneg, hβ_bd, (sq_nonneg ‖Q z‖ : 0 ≤ β), hqh_nn, sq_nonneg M_P]
        have ht2 : 2 * t * α * β ≤ 4 * (M_P + MQ) * MQ * MQ ^ 2 := by
          have hta : t * α ≤ 2 * (M_P + MQ) * MQ := by
            calc t * α ≤ |t * α| := le_abs_self _
              _ = |t| * |α| := abs_mul t α
              _ ≤ 1 * (2 * (M_P + MQ) * MQ) := mul_le_mul ht hα_bd (abs_nonneg _) zero_le_one
              _ = 2 * (M_P + MQ) * MQ := one_mul _
          have h1 : 2 * t * α * β ≤ (2 * (2 * (M_P + MQ) * MQ)) * β :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖Q z‖)
          have h2 : (4 * (M_P + MQ) * MQ) * β ≤ (4 * (M_P + MQ) * MQ) * MQ ^ 2 :=
            mul_le_mul_of_nonneg_left hβ_bd (by positivity)
          linarith only [h1, h2]
        have ht3 : t ^ 2 * β ^ 2 ≤ MQ ^ 2 * MQ ^ 2 := by
          have ht2l : t ^ 2 ≤ 1 := by nlinarith only [abs_le.mp ht]
          have hβ2 : β ^ 2 ≤ MQ ^ 2 * MQ ^ 2 := by
            rw [← sq]; exact pow_le_pow_left₀ (sq_nonneg ‖Q z‖) hβ_bd 2
          calc t ^ 2 * β ^ 2 ≤ 1 * β ^ 2 := mul_le_mul_of_nonneg_right ht2l (sq_nonneg β)
            _ = β ^ 2 := one_mul _
            _ ≤ MQ ^ 2 * MQ ^ 2 := hβ2
        have hcomb : α ^ 2 - 2 * (q z - ‖U.1 z‖ ^ 2) * β + 2 * t * α * β + t ^ 2 * β ^ 2 ≤
            (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2 := by
          have hA : 4 * (M_P + MQ) * MQ ≤ 4 * (M_P + MQ) ^ 2 := by
            nlinarith only [hMP_nn, hMQ_nn, mul_nonneg hMP_nn hMQ_nn]
          have hB : MQ ^ 2 ≤ (M_P + MQ) ^ 2 := by
            nlinarith only [hMP_nn, hMQ_nn, mul_nonneg hMP_nn hMQ_nn]
          have hC : M_P ^ 2 ≤ (M_P + MQ) ^ 2 := by
            nlinarith only [hMP_nn, hMQ_nn, mul_nonneg hMP_nn hMQ_nn]
          have h2 : 4 * (M_P + MQ) * MQ * MQ ^ 2 ≤ 4 * (M_P + MQ) ^ 2 * MQ ^ 2 :=
            mul_le_mul_of_nonneg_right hA (sq_nonneg MQ)
          have h3 : MQ ^ 2 * MQ ^ 2 ≤ (M_P + MQ) ^ 2 * MQ ^ 2 :=
            mul_le_mul_of_nonneg_right hB (sq_nonneg MQ)
          have h4 : 2 * M_P ^ 2 * MQ ^ 2 ≤ 2 * (M_P + MQ) ^ 2 * MQ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg MQ)
          linarith only [hα2, ht1, ht2, ht3, h2, h3, h4]
        have := mul_le_mul_of_nonneg_left hcomb (sq_nonneg t)
        linarith only [this]
      have hBUt : B Ut z = B U z := rfl
      dsimp only [dens]
      rw [hcx, hcy, hBUt, hns_add (covX U z), hns_add (covY U z)]
      have hsplit : (k z * ((‖covX U z‖ ^ 2 + 2 * t * (covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re + t ^ 2 * ‖covX (Q, U.2.1, U.2.2) z‖ ^ 2) +
            (‖covY U z‖ ^ 2 + 2 * t * (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re + t ^ 2 * ‖covY (Q, U.2.1, U.2.2) z‖ ^ 2)) +
          (a z * B U z - H z) ^ 2 / a z + s z / 4 * (q z - ‖U.1 z + (t : ℂ) * Q z‖ ^ 2) ^ 2) / 2 -
        (k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) + (a z * B U z - H z) ^ 2 / a z + s z / 4 * (q z - ‖U.1 z‖ ^ 2) ^ 2) / 2 =
        t * (k z * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
              (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
            s z / 2 * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re) +
        t ^ 2 / 2 * k z * (‖covX (Q, U.2.1, U.2.2) z‖ ^ 2 + ‖covY (Q, U.2.1, U.2.2) z‖ ^ 2) +
        s z / 8 * ((q z - ‖U.1 z + (t : ℂ) * Q z‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2 +
          4 * t * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re) := by ring
      rw [hsplit]
      have hterm1 : t ^ 2 / 2 * k z * (‖covX (Q, U.2.1, U.2.2) z‖ ^ 2 + ‖covY (Q, U.2.1, U.2.2) z‖ ^ 2) ≤
          t ^ 2 * (k z * (MdQ + (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hgrad_bd (by positivity : 0 ≤ t ^ 2 / 2 * k z); linarith
      have hterm2 : s z / 8 * ((q z - ‖U.1 z + (t : ℂ) * Q z‖ ^ 2) ^ 2 - (q z - ‖U.1 z‖ ^ 2) ^ 2 +
            4 * t * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re) ≤
          t ^ 2 * (s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2) := by
        have h1 := (mul_le_mul_of_nonneg_left hpot_bd (by positivity : 0 ≤ s z / 8)).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hs_hi z (subset_closure hz)) (by norm_num : (0 : ℝ) ≤ 8))
            (by positivity : 0 ≤ t ^ 2 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2))
        have h2 : 0 ≤ t ^ 2 * (s_hi / 8 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2) := by positivity
        linarith
      linarith only [hterm1, hterm2]
    have hi_Ut := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens hc hUt_ok)
    have hi_U := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens hc hU)
    have hUQ_ok : okS (Q, U.2.1, U.2.2) := ⟨hQ, hU.2.1, hU.2.2⟩
    have hi_dE : IntegrableOn (fun z => k z * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
        (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
      s z / 2 * (q z - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re) Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((hc.1.continuous.mul
        ((Complex.continuous_re.comp ((contDiff_covX hU).continuous.mul (Complex.continuous_conj.comp (contDiff_covX hUQ_ok).continuous))).add
         (Complex.continuous_re.comp ((contDiff_covY hU).continuous.mul (Complex.continuous_conj.comp (contDiff_covY hUQ_ok).continuous))))).sub
        (((hc.2.2.1.continuous.div_const 2).mul (hc.2.2.2.1.continuous.sub (hU.1.continuous.norm.pow 2))).mul
          (Complex.continuous_re.comp (hU.1.continuous.mul (Complex.continuous_conj.comp hQ.continuous))))).continuousOn
    let g_bd : ℂ → ℝ := fun z => k z * (MdQ + (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2) +
      s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2
    have hi_bd : IntegrableOn g_bd Ω :=
      intOn_of_contOn_compact hΩ.2.2.1 ((hc.1.continuous.mul (continuous_const.add
        (((hU.2.1.continuous.pow 2).add (hU.2.2.continuous.pow 2)).mul (hQ.continuous.norm.pow 2)))).add continuous_const).continuousOn
    have hvol_lt : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top
    have hint_bd_le : ∫ z in Ω, g_bd z ≤ C_Q := by
      have hi1 : IntegrableOn (fun z => k_hi * (MdQ + (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2)) Ω :=
        intOn_of_contOn_compact hΩ.2.2.1 (continuous_const.mul (continuous_const.add
          (((hU.2.1.continuous.pow 2).add (hU.2.2.continuous.pow 2)).mul (hQ.continuous.norm.pow 2)))).continuousOn
      have hi2 : IntegrableOn (fun _ : ℂ => s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2) Ω :=
        integrableOn_const hvol_lt.ne
      have h1 : ∫ z in Ω, g_bd z ≤ ∫ z in Ω, (k_hi * (MdQ + (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2) +
          s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2) :=
        setIntegral_mono_on hi_bd (hi1.add hi2) hΩ.1.measurableSet fun z hz => by
          dsimp [g_bd]; gcongr; exact hk_hi z (subset_closure hz)
      have h2 : ∫ z in Ω, (k_hi * (MdQ + (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2) +
          s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2) =
          k_hi * (MdQ * (volume Ω).toReal + ∫ z in Ω, (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2) +
          s_hi / 4 * (2 * q_hi + 11 * (M_P + MQ) ^ 2) * MQ ^ 2 * (volume Ω).toReal := by
        have hiQ_term : IntegrableOn (fun z => (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2) Ω :=
          intOn_of_contOn_compact hΩ.2.2.1 (((hU.2.1.continuous.pow 2).add (hU.2.2.continuous.pow 2)).mul (hQ.continuous.norm.pow 2)).continuousOn
        rw [integral_add hi1 hi2, integral_const_mul,
            integral_add (f := fun _ : ℂ => MdQ) (g := fun z : ℂ => (U.2.1 z ^ 2 + U.2.2 z ^ 2) * ‖Q z‖ ^ 2)
              (integrableOn_const hvol_lt.ne) hiQ_term,
            setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]; simp [Measure.real]; ring
      refine h1.trans (h2.le.trans ?_)
      dsimp [C_Q]; nlinarith only [hkh_nn, hA_bd]
    have hle : energy Ω k a s q H Ut - energy Ω k a s q H U ≤ t * dEP + t ^ 2 * C_Q := by
      have hle1 : energy Ω k a s q H Ut - energy Ω k a s q H U ≤ t * dEP + t ^ 2 * ∫ z in Ω, g_bd z := by
        unfold energy
        rw [← integral_sub hi_Ut hi_U, ← integral_const_mul, ← integral_const_mul,
            ← integral_add (hi_dE.const_mul t) (hi_bd.const_mul (t ^ 2))]
        exact setIntegral_mono_on (hi_Ut.sub hi_U) ((hi_dE.const_mul t).add (hi_bd.const_mul (t ^ 2))) hΩ.1.measurableSet hpt
      linarith only [hle1, mul_le_mul_of_nonneg_left hint_bd_le (sq_nonneg t)]
    linarith only [hdiff_nn, hle]
  let t₀ : ℝ := Real.sqrt η
  have ht₀_nn : 0 ≤ t₀ := Real.sqrt_nonneg η
  have ht₀_le : t₀ ≤ 1 := by simpa [t₀] using Real.sqrt_le_sqrt hη_le
  have ht₀_sq : t₀ ^ 2 = η := Real.sq_sqrt hη_nn
  by_cases hη0 : η = 0
  · subst hη0; simp only [Real.sqrt_zero, mul_zero]
    have h0 : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ t * dEP + t ^ 2 * C_Q := fun t ht => by linarith [hvar t ht]
    by_contra hne; push Not at hne
    have hpos : 0 < |dEP| := hne
    let δ := min 1 (|dEP| / (2 * (C_Q + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    have hδ_le : δ ≤ 1 := min_le_left _ _
    have hbad : 0 ≤ -δ * |dEP| + δ ^ 2 * C_Q := by
      by_cases hd : 0 ≤ dEP
      · have := h0 (-δ) (by rwa [abs_neg, abs_of_pos hδ_pos]); rw [abs_of_nonneg hd]; linarith
      · have := h0 δ (by rwa [abs_of_pos hδ_pos]); rw [abs_of_neg (lt_of_not_ge hd)]; linarith
    have hlt : δ * C_Q < |dEP| := calc
      δ * C_Q ≤ (|dEP| / (2 * (C_Q + 1))) * C_Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hCQ_nn
      _ < (|dEP| / (2 * (C_Q + 1))) * (2 * (C_Q + 1)) :=
          mul_lt_mul_of_pos_left (by linarith only [hCQ_nn]) (by positivity)
      _ = |dEP| := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hbad, hlt, hδ_pos]
  · have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (lt_of_le_of_ne hη_nn (Ne.symm hη0))
    have hpick : 0 ≤ η - t₀ * |dEP| + t₀ ^ 2 * C_Q := by
      by_cases hd : 0 ≤ dEP
      · have := hvar (-t₀) (by rwa [abs_neg, abs_of_pos ht₀_pos]); rw [abs_of_nonneg hd]; linarith
      · have := hvar t₀ (by rwa [abs_of_pos ht₀_pos]); rw [abs_of_neg (lt_of_not_ge hd)]; linarith
    rw [ht₀_sq] at hpick
    have hfin : t₀ * |dEP| ≤ t₀ * ((1 + C_Q) * t₀) := by rw [show t₀ * ((1 + C_Q) * t₀) = (1 + C_Q) * t₀ ^ 2 by ring, ht₀_sq]; linarith
    exact le_of_mul_le_mul_left hfin ht₀_pos

/-! ### Part 3: Weak `L²(𝕋²)` compactness and strong-times-weak convergence -/

private lemma parseval_inner_T2 {f g : ℝ × ℝ → ℂ} (hf : MemLp f 2 μT2) (hg : MemLp g 2 μT2) :
    HasSum (fun k : ℤ × ℤ => fcoeff2 f k * starRingEnd ℂ (fcoeff2 g k))
      ((↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, f p * starRingEnd ℂ (g p) ∂μT2) := by
  have h1 := hasSum_sq_fcoeff2 (hf.add hg)
  have h2 := hasSum_sq_fcoeff2 (hf.sub hg)
  have h3 := hasSum_sq_fcoeff2 (hf.add (hg.const_mul Complex.I))
  have h4 := hasSum_sq_fcoeff2 (hf.sub (hg.const_mul Complex.I))
  have h1c : HasSum (fun k => ((‖fcoeff2 (f + g) k‖ ^ 2 : ℝ) : ℂ)) (((twoPi ^ 2)⁻¹ * ∫ p, ‖(f + g) p‖ ^ 2 ∂μT2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum h1
  have h2c : HasSum (fun k => ((‖fcoeff2 (f - g) k‖ ^ 2 : ℝ) : ℂ)) (((twoPi ^ 2)⁻¹ * ∫ p, ‖(f - g) p‖ ^ 2 ∂μT2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum h2
  have h3c : HasSum (fun k => ((‖fcoeff2 (f + fun x => Complex.I * g x) k‖ ^ 2 : ℝ) : ℂ)) (((twoPi ^ 2)⁻¹ * ∫ p, ‖(f + fun x => Complex.I * g x) p‖ ^ 2 ∂μT2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum h3
  have h4c : HasSum (fun k => ((‖fcoeff2 (f - fun x => Complex.I * g x) k‖ ^ 2 : ℝ) : ℂ)) (((twoPi ^ 2)⁻¹ * ∫ p, ‖(f - fun x => Complex.I * g x) p‖ ^ 2 ∂μT2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum h4
  have hcomb := HasSum.mul_left ((4 : ℂ)⁻¹)
    (HasSum.add (HasSum.sub h1c h2c) (HasSum.mul_left Complex.I (HasSum.sub h3c h4c)))
  have hpol : ∀ a b : ℂ, (4 : ℂ)⁻¹ * (((↑(‖a + b‖ ^ 2) : ℂ) - ↑(‖a - b‖ ^ 2)) +
      Complex.I * ((↑(‖a + Complex.I * b‖ ^ 2) : ℂ) - ↑(‖a - Complex.I * b‖ ^ 2))) = a * starRingEnd ℂ b := by
    intro a b; apply Complex.ext <;>
    · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im,
        Complex.re_ofNat, Complex.im_ofNat]; ring
  have hi_f := hf.integrable one_le_two; have hi_g := hg.integrable one_le_two
  have hsum_eq : (4 : ℂ)⁻¹ * (((↑((twoPi ^ 2)⁻¹ * ∫ p, ‖(f + g) p‖ ^ 2 ∂μT2) : ℂ) -
        ↑((twoPi ^ 2)⁻¹ * ∫ p, ‖(f - g) p‖ ^ 2 ∂μT2)) +
      Complex.I * ((↑((twoPi ^ 2)⁻¹ * ∫ p, ‖(f + fun x => Complex.I * g x) p‖ ^ 2 ∂μT2) : ℂ) -
        ↑((twoPi ^ 2)⁻¹ * ∫ p, ‖(f - fun x => Complex.I * g x) p‖ ^ 2 ∂μT2))) =
      ((↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, f p * starRingEnd ℂ (g p) ∂μT2) := by
    have hsum_int : ∀ {u v : ℝ × ℝ → ℂ}, MemLp u 2 μT2 → MemLp v 2 μT2 →
        Integrable (fun p => ((‖u p + v p‖ ^ 2 : ℝ) : ℂ)) μT2 := fun hu hv =>
      (Complex.ofRealCLM.integrable_comp (hu.add hv).norm.integrable_sq)
    have hsum_int' : ∀ {u v : ℝ × ℝ → ℂ}, MemLp u 2 μT2 → MemLp v 2 μT2 →
        Integrable (fun p => ((‖u p - v p‖ ^ 2 : ℝ) : ℂ)) μT2 := fun hu hv =>
      (Complex.ofRealCLM.integrable_comp (hu.sub hv).norm.integrable_sq)
    have hi1 := hsum_int hf hg; have hi2 := hsum_int' hf hg
    have hi3 := hsum_int hf (hg.const_mul Complex.I); have hi4 := hsum_int' hf (hg.const_mul Complex.I)
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    rw [show (↑(∫ p, ‖(f + g) p‖ ^ 2 ∂μT2) : ℂ) = ∫ p, ((‖f p + g p‖ ^ 2 : ℝ) : ℂ) ∂μT2 from integral_ofReal.symm,
        show (↑(∫ p, ‖(f - g) p‖ ^ 2 ∂μT2) : ℂ) = ∫ p, ((‖f p - g p‖ ^ 2 : ℝ) : ℂ) ∂μT2 from integral_ofReal.symm,
        show (↑(∫ p, ‖(f + fun p => Complex.I * g p) p‖ ^ 2 ∂μT2) : ℂ) = ∫ p, ((‖f p + Complex.I * g p‖ ^ 2 : ℝ) : ℂ) ∂μT2 from integral_ofReal.symm,
        show (↑(∫ p, ‖(f - fun p => Complex.I * g p) p‖ ^ 2 ∂μT2) : ℂ) = ∫ p, ((‖f p - Complex.I * g p‖ ^ 2 : ℝ) : ℂ) ∂μT2 from integral_ofReal.symm]
    rw [← mul_sub, ← mul_sub, ← integral_sub hi1 hi2, ← integral_sub hi3 hi4]
    have hfac : ∀ (x y : ℂ), (4 : ℂ)⁻¹ * (((↑(twoPi ^ 2) : ℂ)⁻¹ * x) + Complex.I * ((↑(twoPi ^ 2) : ℂ)⁻¹ * y)) =
        (↑(twoPi ^ 2) : ℂ)⁻¹ * ((4 : ℂ)⁻¹ * (x + Complex.I * y)) := fun x y => by ring
    rw [hfac]; congr 1
    let F1 : ℝ × ℝ → ℂ := fun a => (↑(‖f a + g a‖ ^ 2) : ℂ) - ↑(‖f a - g a‖ ^ 2)
    let F2 : ℝ × ℝ → ℂ := fun a => (↑(‖f a + Complex.I * g a‖ ^ 2) : ℂ) - ↑(‖f a - Complex.I * g a‖ ^ 2)
    have hF1 : Integrable F1 μT2 := hi1.sub hi2
    have hF2 : Integrable F2 μT2 := hi3.sub hi4
    have hI2 : Integrable (fun a => Complex.I * F2 a) μT2 := hF2.const_mul Complex.I
    calc (4 : ℂ)⁻¹ * ((∫ a, F1 a ∂μT2) + Complex.I * ∫ a, F2 a ∂μT2)
        = (4 : ℂ)⁻¹ * ((∫ a, F1 a ∂μT2) + ∫ a, Complex.I * F2 a ∂μT2) := by rw [integral_const_mul]
      _ = (4 : ℂ)⁻¹ * ∫ a, (F1 a + Complex.I * F2 a) ∂μT2 := by rw [integral_add hF1 hI2]
      _ = ∫ a, (4 : ℂ)⁻¹ * (F1 a + Complex.I * F2 a) ∂μT2 := (integral_const_mul _ _).symm
      _ = ∫ p, f p * starRingEnd ℂ (g p) ∂μT2 :=
          integral_congr_ae (Filter.Eventually.of_forall fun p => hpol (f p) (g p))
  rw [← hsum_eq]
  refine hcomb.congr_fun fun k => ?_
  rw [show fcoeff2 (f + g) k = fcoeff2 f k + fcoeff2 g k from fcoeff2_add hi_f hi_g k,
      show fcoeff2 (f - g) k = fcoeff2 f k - fcoeff2 g k from fcoeff2_sub hi_f hi_g k,
      show fcoeff2 (f + fun x => Complex.I * g x) k = fcoeff2 f k + Complex.I * fcoeff2 g k by
        rw [show fcoeff2 (f + fun x => Complex.I * g x) k = fcoeff2 f k + fcoeff2 (fun x => Complex.I * g x) k from
          fcoeff2_add hi_f (hi_g.const_mul Complex.I) k, fcoeff2_smul],
      show fcoeff2 (f - fun x => Complex.I * g x) k = fcoeff2 f k - Complex.I * fcoeff2 g k by
        rw [show fcoeff2 (f - fun x => Complex.I * g x) k = fcoeff2 f k - fcoeff2 (fun x => Complex.I * g x) k from
          fcoeff2_sub hi_f (hi_g.const_mul Complex.I) k, fcoeff2_smul]]
  exact (hpol _ _).symm

private lemma diag_subseq {α : Type*} [Encodable α] (a : α → ℕ → ℂ) {B : ℝ}
    (hbd : ∀ k n, ‖a k n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (c : α → ℂ), StrictMono φ ∧ ∀ k, Tendsto (fun n => a k (φ n)) atTop (𝓝 (c k)) := by
  have hstep : ∀ (ψ : ℕ → ℕ) (k : α), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (z : ℂ), StrictMono τ ∧ Tendsto (fun n => a k (ψ (τ n))) atTop (𝓝 z) := fun ψ k _ => by
    obtain ⟨z, _, τ, hτ, hlim⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq
      (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact hbd k (ψ n))
    exact ⟨τ, z, hτ, hlim⟩
  let nextSub : (ψ : {p : ℕ → ℕ // StrictMono p}) → ℕ → {p : ℕ → ℕ // StrictMono p} := fun ψ m =>
    match Encodable.decode (α := α) m with
    | none => ψ
    | some k => ⟨ψ.1 ∘ Classical.choose (hstep ψ.1 k ψ.2),
        ψ.2.comp (Classical.choose_spec (Classical.choose_spec (hstep ψ.1 k ψ.2))).1⟩
  have hnext_lim : ∀ (ψ : {p : ℕ → ℕ // StrictMono p}) (m : ℕ) (k : α), Encodable.decode (α := α) m = some k →
      ∃ z : ℂ, Tendsto (fun n => a k ((nextSub ψ m).1 n)) atTop (𝓝 z) := fun ψ m k hk => by
    dsimp [nextSub]; rw [hk]
    exact ⟨Classical.choose (Classical.choose_spec (hstep ψ.1 k ψ.2)),
      (Classical.choose_spec (Classical.choose_spec (hstep ψ.1 k ψ.2))).2⟩
  have hnext_fac : ∀ (ψ : {p : ℕ → ℕ // StrictMono p}) (m : ℕ),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (nextSub ψ m).1 = ψ.1 ∘ τ := fun ψ m => by
    dsimp [nextSub]; split
    · exact ⟨id, strictMono_id, rfl⟩
    · rename_i k _
      exact ⟨Classical.choose (hstep ψ.1 k ψ.2),
        (Classical.choose_spec (Classical.choose_spec (hstep ψ.1 k ψ.2))).1, rfl⟩
  let seq : ℕ → {p : ℕ → ℕ // StrictMono p} := Nat.rec ⟨id, strictMono_id⟩ fun m prev => nextSub prev m
  have hfac_all : ∀ m n, m ≤ n → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (seq n).1 = (seq m).1 ∘ ψ := fun m n hmn => by
    induction n with
    | zero => rw [Nat.eq_zero_of_le_zero hmn]; exact ⟨id, strictMono_id, rfl⟩
    | succ n ih =>
      by_cases h : m = n + 1
      · subst h; exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨ψ₁, hψ₁, hf₁⟩ := ih (by omega)
        obtain ⟨τ, hτ, hf₂⟩ := hnext_fac (seq n) n
        exact ⟨ψ₁ ∘ τ, hψ₁.comp hτ, by change (nextSub (seq n) n).1 = _; rw [hf₂, hf₁]; rfl⟩
  let φ : ℕ → ℕ := fun n => (seq n).1 n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n => by
    obtain ⟨τ, hτ, hf⟩ := hnext_fac (seq n) n
    have heq : φ (n + 1) = (seq n).1 (τ (n + 1)) := by change (nextSub (seq n) n).1 (n + 1) = _; rw [hf]; rfl
    rw [heq]; exact (seq n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1)))
  have hc_ex : ∀ k : α, ∃ z : ℂ, Tendsto (fun n => a k (φ n)) atTop (𝓝 z) := fun k => by
    let m := Encodable.encode k
    obtain ⟨z, hlim⟩ := hnext_lim (seq m) m k (Encodable.encodek k)
    refine ⟨z, ?_⟩
    rw [Metric.tendsto_atTop] at hlim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨max (m + 1) N, fun n hn => ?_⟩
    obtain ⟨ψ, hψ, hf⟩ := hfac_all (m + 1) n ((le_max_left _ _).trans hn)
    have heq : φ n = (seq (m + 1)).1 (ψ n) := congrFun hf n
    rw [heq]; exact hN (ψ n) (((le_max_right _ _).trans hn).trans (hψ.id_le n))
  choose c hc using hc_ex
  exact ⟨φ, c, hφ_mono, hc⟩

/-- Weak `L²(𝕋²)` sequential compactness via Fourier diagonalization. -/
lemma torus_weak_l2_subseq {u : ℕ → ℝ × ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n, MemLp (u n) 2 μT2)
    (hbd : ∀ n, ∫ p, ‖u n p‖ ^ 2 ∂μT2 ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : Lp ℂ 2 μT2),
      StrictMono φ ∧
      (∫ p, ‖f p‖ ^ 2 ∂μT2 ≤ C) ∧
      (∀ k : ℤ × ℤ, Tendsto (fun n => fcoeff2 (u (φ n)) k) atTop (𝓝 (fcoeff2 f k))) ∧
      (∀ g : ℝ × ℝ → ℂ, MemLp g 2 μT2 →
        Tendsto (fun n => ∫ p, u (φ n) p * starRingEnd ℂ (g p) ∂μT2) atTop
          (𝓝 (∫ p, f p * starRingEnd ℂ (g p) ∂μT2))) := by
  have hfc_sum : ∀ n, Summable (fun k : ℤ × ℤ => ‖fcoeff2 (u n) k‖ ^ 2) := fun n =>
    (hasSum_sq_fcoeff2 (hu n)).summable
  have hfc_tsum : ∀ n, ∑' k : ℤ × ℤ, ‖fcoeff2 (u n) k‖ ^ 2 ≤ C / twoPi ^ 2 := fun n => by
    rw [(hasSum_sq_fcoeff2 (hu n)).tsum_eq, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hbd n) (by positivity)
  have hfc_bd : ∀ k n, ‖fcoeff2 (u n) k‖ ≤ Real.sqrt (C / twoPi ^ 2) := fun k n =>
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
      (((hfc_sum n).le_tsum k fun _ _ => sq_nonneg _).trans (hfc_tsum n)))
  obtain ⟨φ, c, hφ_mono, hc_tend⟩ := diag_subseq (fun k n => fcoeff2 (u n) k) hfc_bd
  have hc_fin : ∀ s : Finset (ℤ × ℤ), ∑ k ∈ s, ‖c k‖ ^ 2 ≤ C / twoPi ^ 2 := fun s => by
    have ht : Tendsto (fun n => ∑ k ∈ s, ‖fcoeff2 (u (φ n)) k‖ ^ 2) atTop (𝓝 (∑ k ∈ s, ‖c k‖ ^ 2)) :=
      Finset.induction_on s (by simp) fun a t ha ih => by
        simpa [Finset.sum_insert ha] using ((hc_tend a).norm.pow 2).add ih
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun n =>
      ((hfc_sum (φ n)).sum_le_tsum s fun _ _ => sq_nonneg _).trans (hfc_tsum (φ n)))
  have hc_l2 : Summable (fun k : ℤ × ℤ => ‖c k‖ ^ 2) := summable_of_sum_le (fun _ => sq_nonneg _) hc_fin
  obtain ⟨f, hf_fc, _⟩ := torus_l2_of_ell2 hc_l2
  have hf_bd : ∫ p, ‖f p‖ ^ 2 ∂μT2 ≤ C := by
    have h1 := (hasSum_sq_fcoeff2 (Lp.memLp f)).tsum_eq
    have h2 : ∑' k, ‖fcoeff2 f k‖ ^ 2 ≤ C / twoPi ^ 2 := by
      rw [show (fun k => ‖fcoeff2 f k‖ ^ 2) = fun k => ‖c k‖ ^ 2 from funext fun k => by rw [hf_fc k]]
      exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hc_fin
    rw [h1] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_pos_of_pos twoPi_pos).le
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 twoPi_pos.ne'), one_mul,
         mul_div_cancel₀ _ (pow_ne_zero 2 twoPi_pos.ne')] at h3
  have hweak : ∀ g : ℝ × ℝ → ℂ, MemLp g 2 μT2 →
      Tendsto (fun n => ∫ p, u (φ n) p * starRingEnd ℂ (g p) ∂μT2) atTop
        (𝓝 (∫ p, f p * starRingEnd ℂ (g p) ∂μT2)) := fun g hg => by
    have hpg : ∀ n, ∫ p, u (φ n) p * starRingEnd ℂ (g p) ∂μT2 =
        (↑(twoPi ^ 2) : ℂ) * ∑' k, fcoeff2 (u (φ n)) k * starRingEnd ℂ (fcoeff2 g k) := fun n => by
      have hp := (parseval_inner_T2 (hu (φ n)) hg).tsum_eq.symm
      calc ∫ p, u (φ n) p * starRingEnd ℂ (g p) ∂μT2
          = (↑(twoPi ^ 2) : ℂ) * ((↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, u (φ n) p * starRingEnd ℂ (g p) ∂μT2) := by
              rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast pow_ne_zero 2 twoPi_pos.ne'), one_mul]
        _ = (↑(twoPi ^ 2) : ℂ) * ∑' k, fcoeff2 (u (φ n)) k * starRingEnd ℂ (fcoeff2 g k) := by rw [hp]
    have hpf : ∫ p, f p * starRingEnd ℂ (g p) ∂μT2 =
        (↑(twoPi ^ 2) : ℂ) * ∑' k, fcoeff2 f k * starRingEnd ℂ (fcoeff2 g k) := by
      have hp := (parseval_inner_T2 (Lp.memLp f) hg).tsum_eq.symm
      calc ∫ p, f p * starRingEnd ℂ (g p) ∂μT2
          = (↑(twoPi ^ 2) : ℂ) * ((↑(twoPi ^ 2) : ℂ)⁻¹ * ∫ p, f p * starRingEnd ℂ (g p) ∂μT2) := by
              rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast pow_ne_zero 2 twoPi_pos.ne'), one_mul]
        _ = (↑(twoPi ^ 2) : ℂ) * ∑' k, fcoeff2 f k * starRingEnd ℂ (fcoeff2 g k) := by rw [hp]
    simp_rw [hpg, hpf]
    refine tendsto_const_nhds.mul ?_
    rw [Metric.tendsto_atTop]; intro ε hε
    have hg_sum := (hasSum_sq_fcoeff2 hg).summable
    let δ : ℝ := ε ^ 2 / (16 * (C / twoPi ^ 2 + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨box, hbox⟩ : ∃ box : Finset (ℤ × ℤ), ∑' k, (if k ∈ box then (0 : ℝ) else ‖fcoeff2 g k‖ ^ 2) < δ := by
      have hfin_ex : ∃ box : Finset (ℤ × ℤ), (∑' k, ‖fcoeff2 g k‖ ^ 2) - ∑ k ∈ box, ‖fcoeff2 g k‖ ^ 2 < δ := by
        obtain ⟨box, hbox'⟩ := Metric.tendsto_atTop.mp (hg_sum.hasSum : Tendsto (fun s : Finset (ℤ × ℤ) => ∑ k ∈ s, ‖fcoeff2 g k‖ ^ 2) atTop (𝓝 (∑' k, ‖fcoeff2 g k‖ ^ 2))) δ hδ_pos
        refine ⟨box, ?_⟩
        have hle := hg_sum.sum_le_tsum box fun _ _ => sq_nonneg _
        have := hbox' box le_rfl; rw [Real.dist_eq, abs_of_nonpos (by linarith)] at this; linarith
      obtain ⟨box, hbox'⟩ := hfin_ex
      refine ⟨box, ?_⟩
      have hs1 : Summable (fun k => if k ∈ box then ‖fcoeff2 g k‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := box) fun k hk => by simp [hk]
      have hs2 : Summable (fun k => if k ∈ box then (0 : ℝ) else ‖fcoeff2 g k‖ ^ 2) :=
        hg_sum.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => by split_ifs <;> simp)
      have hsp : ∑' k, ‖fcoeff2 g k‖ ^ 2 = (∑ k ∈ box, ‖fcoeff2 g k‖ ^ 2) + ∑' k, (if k ∈ box then (0 : ℝ) else ‖fcoeff2 g k‖ ^ 2) := by
        rw [show (fun k => ‖fcoeff2 g k‖ ^ 2) = fun k => (if k ∈ box then ‖fcoeff2 g k‖ ^ 2 else 0) + (if k ∈ box then (0 : ℝ) else ‖fcoeff2 g k‖ ^ 2) from funext fun k => by split_ifs <;> ring,
            hs1.tsum_add hs2, tsum_eq_sum (s := box) fun k hk => by simp [hk]]
        congr 1; exact Finset.sum_congr rfl fun k hk => by simp [hk]
      linarith
    have hfin_t : Tendsto (fun n => ∑ k ∈ box, (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)) atTop (𝓝 0) :=
      Finset.induction_on box (by simp) fun a t ha ih => by
        simpa [Finset.sum_insert ha, hf_fc a] using (((hc_tend a).sub_const (c a)).mul_const _).add ih
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_t (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hsd : Summable (fun k => ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ ^ 2) :=
      (((hfc_sum (φ n)).add (hasSum_sq_fcoeff2 (Lp.memLp f)).summable).mul_left 2).of_nonneg_of_le
        (fun _ => sq_nonneg _) fun k => by
          have := norm_sub_le (fcoeff2 (u (φ n)) k) (fcoeff2 f k)
          nlinarith [norm_nonneg (fcoeff2 (u (φ n)) k - fcoeff2 f k), norm_nonneg (fcoeff2 (u (φ n)) k),
            norm_nonneg (fcoeff2 f k), sq_nonneg (‖fcoeff2 (u (φ n)) k‖ - ‖fcoeff2 f k‖)]
    have hsd_le : ∑' k, ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ ^ 2 ≤ 4 * (C / twoPi ^ 2) := by
      have hf_t : ∑' k, ‖fcoeff2 f k‖ ^ 2 ≤ C / twoPi ^ 2 := by
        rw [show (fun k => ‖fcoeff2 f k‖ ^ 2) = fun k => ‖c k‖ ^ 2 from funext fun k => by rw [hf_fc k]]
        exact Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hc_fin
      calc ∑' k, ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ ^ 2
          ≤ ∑' k, 2 * (‖fcoeff2 (u (φ n)) k‖ ^ 2 + ‖fcoeff2 f k‖ ^ 2) :=
            hsd.tsum_le_tsum (fun k => by
              have := norm_sub_le (fcoeff2 (u (φ n)) k) (fcoeff2 f k)
              nlinarith [norm_nonneg (fcoeff2 (u (φ n)) k - fcoeff2 f k), norm_nonneg (fcoeff2 (u (φ n)) k),
                norm_nonneg (fcoeff2 f k), sq_nonneg (‖fcoeff2 (u (φ n)) k‖ - ‖fcoeff2 f k‖)])
              (((hfc_sum (φ n)).add (hasSum_sq_fcoeff2 (Lp.memLp f)).summable).mul_left 2)
        _ = 2 * ((∑' k, ‖fcoeff2 (u (φ n)) k‖ ^ 2) + ∑' k, ‖fcoeff2 f k‖ ^ 2) := by
            rw [tsum_mul_left, (hfc_sum (φ n)).tsum_add (hasSum_sq_fcoeff2 (Lp.memLp f)).summable]
        _ ≤ 4 * (C / twoPi ^ 2) := by linarith [hfc_tsum (φ n), hf_t]
    have hsp_c : (∑' k, fcoeff2 (u (φ n)) k * starRingEnd ℂ (fcoeff2 g k)) -
        ∑' k, fcoeff2 f k * starRingEnd ℂ (fcoeff2 g k) =
        (∑ k ∈ box, (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)) +
        ∑' k, (if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)) := by
      have hs_u : Summable (fun k => fcoeff2 (u (φ n)) k * starRingEnd ℂ (fcoeff2 g k)) :=
        (parseval_inner_T2 (hu (φ n)) hg).summable
      have hs_f : Summable (fun k => fcoeff2 f k * starRingEnd ℂ (fcoeff2 g k)) :=
        (parseval_inner_T2 (Lp.memLp f) hg).summable
      have hs_df : Summable (fun k => (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)) :=
        (hs_u.sub hs_f).congr fun k => by ring
      have hs1 : Summable (fun k => if k ∈ box then (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k) else 0) :=
        summable_of_ne_finset_zero (s := box) fun k hk => by simp [hk]
      have hs2 : Summable (fun k => if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)) :=
        (hs_df.sub hs1).congr fun k => by split_ifs <;> ring
      rw [← hs_u.tsum_sub hs_f, show (fun k => fcoeff2 (u (φ n)) k * starRingEnd ℂ (fcoeff2 g k) -
          fcoeff2 f k * starRingEnd ℂ (fcoeff2 g k)) = fun k =>
          (if k ∈ box then (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k) else 0) +
          (if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)) from
          funext fun k => by split_ifs <;> ring,
          hs1.tsum_add hs2, tsum_eq_sum (s := box) fun k hk => by simp [hk]]
      congr 1; exact Finset.sum_congr rfl fun k hk => by simp [hk]
    have htail_bd : ‖∑' k, (if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k))‖ ≤ ε / 2 := by
      have hs_tail_norm : Summable (fun k => ‖if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)‖) := by
        refine (hsd.add (hg_sum.of_nonneg_of_le (fun _ => sq_nonneg _) fun _ => le_rfl)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
        split_ifs
        · rw [norm_zero]; positivity
        · rw [norm_mul, Complex.norm_conj]; nlinarith [sq_nonneg (‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ - ‖fcoeff2 g k‖)]
      have htsum_amgm : ∀ t : ℝ, 0 < t →
          ∑' k, ‖if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)‖ ≤
          (t / 2) * (∑' k, ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ ^ 2) +
          (2 * t)⁻¹ * (∑' k, if k ∈ box then (0 : ℝ) else ‖fcoeff2 g k‖ ^ 2) := fun t ht => by
        have hsg : Summable (fun k => if k ∈ box then (0 : ℝ) else ‖fcoeff2 g k‖ ^ 2) :=
          hg_sum.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => by split_ifs <;> simp)
        calc ∑' k, ‖if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)‖
            ≤ ∑' k, ((t / 2) * ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ ^ 2 + (2 * t)⁻¹ * (if k ∈ box then (0 : ℝ) else ‖fcoeff2 g k‖ ^ 2)) :=
              hs_tail_norm.tsum_le_tsum (fun k => by
                split_ifs
                · rw [norm_zero]; positivity
                · rw [norm_mul, Complex.norm_conj]
                  have hs := sq_nonneg (t * ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ - ‖fcoeff2 g k‖)
                  have := div_le_div_of_nonneg_right (by linarith only [hs] : 2 * t * ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ * ‖fcoeff2 g k‖ ≤
                    t ^ 2 * ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ ^ 2 + ‖fcoeff2 g k‖ ^ 2) (by positivity : 0 ≤ 2 * t)
                  field_simp [ht.ne'] at this ⊢; linarith)
                ((hsd.mul_left _).add (hsg.mul_left _))
          _ = _ := by rw [(hsd.mul_left _).tsum_add (hsg.mul_left _), tsum_mul_left, tsum_mul_left]
      let A : ℝ := 4 * (C / twoPi ^ 2 + 1)
      have hA_pos : 0 < A := by positivity
      let t₀ : ℝ := ε / (2 * A)
      have ht₀_pos : 0 < t₀ := by positivity
      calc ‖∑' k, (if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k))‖
          ≤ ∑' k, ‖if k ∈ box then (0 : ℂ) else (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)‖ :=
            norm_tsum_le_tsum_norm hs_tail_norm
        _ ≤ (t₀ / 2) * A + (2 * t₀)⁻¹ * δ := by
            have h1 := htsum_amgm t₀ ht₀_pos
            have h2 : ∑' k, ‖fcoeff2 (u (φ n)) k - fcoeff2 f k‖ ^ 2 ≤ A := by dsimp [A]; linarith [hsd_le]
            linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ t₀ / 2),
                      mul_le_mul_of_nonneg_left hbox.le (by positivity : 0 ≤ (2 * t₀)⁻¹)]
        _ = ε / 2 := by dsimp [t₀, δ, A]; field_simp [hε.ne', (by positivity : C / twoPi ^ 2 + 1 ≠ 0)]; ring
    rw [dist_eq_norm, hsp_c]
    have hfb : ‖∑ k ∈ box, (fcoeff2 (u (φ n)) k - fcoeff2 f k) * starRingEnd ℂ (fcoeff2 g k)‖ < ε / 2 := by
      simpa [dist_zero_right] using hN n hn
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨φ, f, hφ_mono, hf_bd, fun k => by simpa [hf_fc k] using hc_tend k, hweak⟩

/-- Strong `L²` times weak `L²` convergence on a measurable set `S`. -/
lemma tendsto_integral_weak_mul_strong {S : Set ℂ} (hS : MeasurableSet S)
    {u : ℕ → ℂ → ℂ} {u₀ : ℂ → ℂ} {v : ℕ → ℂ → ℂ} {v₀ : ℂ → ℂ} {C : ℝ}
    (hC : 0 ≤ C)
    (hu_l2 : ∀ n, MemLp (u n) 2 (volume.restrict S)) (_hu0_l2 : MemLp u₀ 2 (volume.restrict S))
    (hu_bd : ∀ n, ∫ z in S, ‖u n z‖ ^ 2 ≤ C)
    (hv_l2 : ∀ n, MemLp (v n) 2 (volume.restrict S)) (hv0_l2 : MemLp v₀ 2 (volume.restrict S))
    (hv_strong : Tendsto (fun n => ∫ z in S, ‖v n z - v₀ z‖ ^ 2) atTop (𝓝 0))
    (hu_weak : ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict S) →
      Tendsto (fun n => ∫ z in S, u n z * starRingEnd ℂ (g z)) atTop
        (𝓝 (∫ z in S, u₀ z * starRingEnd ℂ (g z)))) :
    Tendsto (fun n => ∫ z in S, u n z * starRingEnd ℂ (v n z)) atTop
      (𝓝 (∫ z in S, u₀ z * starRingEnd ℂ (v₀ z))) := by
  have _ := hS
  have hdiff_0 : Tendsto (fun n => ∫ z in S, u n z * starRingEnd ℂ (v n z - v₀ z)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv_strong (ε ^ 2 / (C + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hcs : ‖∫ z in S, u n z * starRingEnd ℂ (v n z - v₀ z)‖ ≤
        Real.sqrt (∫ z in S, ‖u n z‖ ^ 2) * Real.sqrt (∫ z in S, ‖v n z - v₀ z‖ ^ 2) := by
      have hi1 := norm_integral_le_integral_norm (fun z => u n z * starRingEnd ℂ (v n z - v₀ z)) (μ := volume.restrict S)
      have hhold := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume.restrict S)
        (by constructor <;> norm_num) (hu_l2 n) ((hv_l2 n).sub hv0_l2)
      have hr1 : (∫ z in S, ‖u n z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in S, ‖u n z‖ ^ 2) := by
        rw [show (fun z => ‖u n z‖ ^ (2 : ℝ)) = fun z => ‖u n z‖ ^ 2 from funext fun _ => Real.rpow_two _, Real.sqrt_eq_rpow]
      have hr2 : (∫ z in S, ‖(v n - v₀) z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z in S, ‖v n z - v₀ z‖ ^ 2) := by
        rw [show (fun z => ‖(v n - v₀) z‖ ^ (2 : ℝ)) = fun z => ‖v n z - v₀ z‖ ^ 2 from funext fun _ => Real.rpow_two _, Real.sqrt_eq_rpow]
      rw [hr1, hr2] at hhold
      exact hi1.trans ((by simp_rw [norm_mul, Complex.norm_conj] : ∫ z in S, ‖u n z * starRingEnd ℂ (v n z - v₀ z)‖ = ∫ z in S, ‖u n z‖ * ‖v n z - v₀ z‖).le.trans hhold)
    have hlt : ∫ z in S, ‖v n z - v₀ z‖ ^ 2 < ε ^ 2 / (C + 1) := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
    have hprod : (∫ z in S, ‖u n z‖ ^ 2) * (∫ z in S, ‖v n z - v₀ z‖ ^ 2) < ε ^ 2 := by
      calc (∫ z in S, ‖u n z‖ ^ 2) * (∫ z in S, ‖v n z - v₀ z‖ ^ 2)
          ≤ C * (∫ z in S, ‖v n z - v₀ z‖ ^ 2) := mul_le_mul_of_nonneg_right (hu_bd n) (integral_nonneg fun _ => sq_nonneg _)
        _ ≤ C * (ε ^ 2 / (C + 1)) := mul_le_mul_of_nonneg_left hlt.le hC
        _ < (C + 1) * (ε ^ 2 / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
        _ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
    exact hcs.trans_lt (by rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
                           exact (Real.sqrt_lt_sqrt (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) hprod).trans_eq (Real.sqrt_sq hε.le))
  have hw := hu_weak v₀ hv0_l2
  have hsum := hdiff_0.add hw
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  have hconj_l2 : ∀ {w : ℂ → ℂ}, MemLp w 2 (volume.restrict S) → MemLp (fun z => starRingEnd ℂ (w z)) 2 (volume.restrict S) :=
    fun hw => hw.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => by rw [Complex.norm_conj])
  have hi1 : IntegrableOn (fun z => u n z * starRingEnd ℂ (v n z - v₀ z)) S :=
    (hu_l2 n).integrable_mul (hconj_l2 ((hv_l2 n).sub hv0_l2))
  have hi2 : IntegrableOn (fun z => u n z * starRingEnd ℂ (v₀ z)) S :=
    (hu_l2 n).integrable_mul (hconj_l2 hv0_l2)
  rw [← integral_add hi1 hi2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [map_sub]; ring)

/-- If `f_n ⇀ f` weakly in `L²(Ω)` and `f_n ≥ -δ_n → 0` a.e. on `Ω`, then `f ≥ 0` a.e. on `Ω`. -/
lemma nonneg_of_weak_l2_lim {Ω : Set ℂ} (_hΩo : IsOpen Ω) (hvol : volume Ω < ⊤)
    {f : ℕ → ℂ → ℝ} {f₀ : ℂ → ℝ} {δ : ℕ → ℝ}
    (hf_l2 : ∀ n, MemLp f₀ 2 (volume.restrict Ω) ∧ MemLp (f n) 2 (volume.restrict Ω))
    (hδ_t : Tendsto δ atTop (𝓝 0))
    (hf_lo : ∀ n, ∀ᵐ z ∂(volume.restrict Ω), -δ n ≤ f n z)
    (hweak : ∀ g : ℂ → ℝ, MemLp g 2 (volume.restrict Ω) →
      Tendsto (fun n => ∫ z in Ω, f n z * g z) atTop (𝓝 (∫ z in Ω, f₀ z * g z))) :
    ∀ᵐ z ∂(volume.restrict Ω), 0 ≤ f₀ z := by
  let g : ℂ → ℝ := fun z => max (-f₀ z) 0
  have hg_nn : ∀ z, 0 ≤ g z := fun _ => le_max_right _ _
  have hg_l2 : MemLp g 2 (volume.restrict Ω) :=
    (hf_l2 0).1.norm.mono' ((hf_l2 0).1.aestronglyMeasurable.neg.sup aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun z => by
        dsimp [g]; rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  have hlim_ge : 0 ≤ ∫ z in Ω, f₀ z * g z := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hg_int : IntegrableOn g Ω := hg_l2.integrable one_le_two
    have hlo_t : Tendsto (fun n => -δ n * ∫ z in Ω, g z) atTop (𝓝 0) := by
      simpa using hδ_t.neg.mul_const (∫ z in Ω, g z)
    exact le_of_tendsto_of_tendsto hlo_t (hweak g hg_l2) (Filter.Eventually.of_forall fun n => by
      dsimp only
      rw [← integral_const_mul]
      exact integral_mono_ae (hg_int.const_mul (-δ n)) ((hf_l2 n).2.integrable_mul hg_l2)
        ((hf_lo n).mono fun z hz => mul_le_mul_of_nonneg_right hz (hg_nn z)))
  have hprod_le : ∀ z, f₀ z * g z = -(g z ^ 2) := fun z => by
    dsimp [g]; by_cases h : f₀ z ≤ 0
    · rw [max_eq_left (by linarith)]; ring
    · push Not at h; rw [max_eq_right (by linarith)]; ring
  have hsq_0 : ∫ z in Ω, g z ^ 2 = 0 := by
    have heq : ∫ z in Ω, f₀ z * g z = -∫ z in Ω, g z ^ 2 := by
      rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall hprod_le)
    linarith [integral_nonneg (μ := volume.restrict Ω) fun z => sq_nonneg (g z), hlim_ge, heq]
  have hgm := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (g z)) hg_l2.integrable_sq).mp hsq_0
  exact hgm.mono fun z hz => by
    dsimp only [Pi.pow_apply, Pi.zero_apply] at hz
    have hgz : g z = 0 := by nlinarith only [hz, hg_nn z]
    have hle : -f₀ z ≤ 0 := (le_max_left (-f₀ z) 0).trans_eq hgz
    linarith

end Compact
end GeoFreeBdy
