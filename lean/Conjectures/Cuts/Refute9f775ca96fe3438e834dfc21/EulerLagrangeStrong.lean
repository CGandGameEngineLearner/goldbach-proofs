import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangePDE

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

lemma cont_dxC_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dxC f) := by
  rw [show dxC f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
    dxC_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)]
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma cont_dyC_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dyC f) := by
  rw [show dyC f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
    dyC_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)]
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma cont_covX {U : Field} (hU : okF U) : Continuous (covX U) :=
  (cont_dxC_of_contDiff (hU.1.of_le (by simp))).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul hU.1.continuous)

lemma cont_covY {U : Field} (hU : okF U) : Continuous (covY U) :=
  (cont_dyC_of_contDiff (hU.1.of_le (by simp))).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul hU.1.continuous)

lemma contDiff_covX {U : Field} (hU : okF U) : ContDiff ℝ 1 (covX U) := by
  have hdx : ContDiff ℝ 1 (dxC U.1) := by
    rw [show dxC U.1 = fun z => (fderiv ℝ U.1 z) 1 from funext fun z =>
      dxC_eq_fderiv ((hU.1.differentiable (by simp)).differentiableAt)]
    exact ((hU.1.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact hdx.sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hU.2.1.of_le (by simp)))).mul (hU.1.of_le (by simp)))

lemma contDiff_covY {U : Field} (hU : okF U) : ContDiff ℝ 1 (covY U) := by
  have hdy : ContDiff ℝ 1 (dyC U.1) := by
    rw [show dyC U.1 = fun z => (fderiv ℝ U.1 z) Complex.I from funext fun z =>
      dyC_eq_fderiv ((hU.1.differentiable (by norm_num)).differentiableAt)]
    exact ((hU.1.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact hdy.sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hU.2.2.of_le (by simp)))).mul (hU.1.of_le (by simp)))

lemma contDiff_magB {U : Field} (hU : okF U) : ContDiff ℝ 1 (magB U) := by
  have hdx : ContDiff ℝ 1 (dx U.2.2) := by
    rw [show dx U.2.2 = fun z => (fderiv ℝ U.2.2 z) 1 from funext fun z =>
      dx_eq_fderiv ((hU.2.2.differentiable (by simp)).differentiableAt)]
    exact ((hU.2.2.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdy : ContDiff ℝ 1 (dy U.2.1) := by
    rw [show dy U.2.1 = fun z => (fderiv ℝ U.2.1 z) Complex.I from funext fun z =>
      dy_eq_fderiv ((hU.2.1.differentiable (by simp)).differentiableAt)]
    exact ((hU.2.1.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact hdx.sub hdy

lemma hint_unitDisk_of_cont {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f unitDisk volume :=
  (hf.continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure

lemma magB_dx_eq {K h : ℝ} {U : Field} (hmin : minimF K h U) :
    ∀ z ∈ unitDisk, dx (magB U) z = -(covY U z * starRingEnd ℂ (U.1 z)).im := by
  have hU := hmin.1
  have hB_cd : ContDiff ℝ 1 (magB U) := contDiff_magB hU
  have hJ_c : Continuous (fun z => (covY U z * starRingEnd ℂ (U.1 z)).im) :=
    Complex.continuous_im.comp ((cont_covY hU).mul (Complex.continuous_conj.comp hU.1.continuous))
  have horth : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → (∀ z : ℂ, z ∉ unitDisk → φ z = 0) →
      ∫ z in unitDisk, (dx (magB U) z + (covY U z * starRingEnd ℂ (U.1 z)).im) * φ z = 0 := by
    intro φ hφ hsupp
    have hbd : ∀ z ∈ frontier unitDisk, φ z = 0 := fun z hz => hsupp z (by
      rw [unitDisk_frontier, mem_sphere_zero_iff_norm] at hz
      simp [unitDisk, hz])
    have hz := firstVarG_eq_zero_of_c1 (R := 1) (by norm_num) hmin (Φ := (fun _ => 0, fun _ => 0, φ))
      contDiff_const contDiff_const hφ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun z hz => hsupp z (by simp [unitDisk]; linarith))
    have hrew : firstVarG K h U (fun _ => 0, fun _ => 0, φ) =
        ∫ z in unitDisk, (-(covY U z * starRingEnd ℂ (U.1 z)).im * φ z + (magB U z - h) * dx φ z) := by
      unfold firstVarG; refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z _ => ?_
      unfold firstVarIntegrand dCovX dCovY magB dxC dyC dx dy
      simp only [deriv_const, sub_zero, zero_sub, map_zero,
        mul_zero, Complex.zero_re, zero_add, add_zero, map_neg, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hrew] at hz
    have hibp := ibp_dx_unitDisk_zero (f := fun z => magB U z - h) (g := φ) (hB_cd.sub contDiff_const) hφ hbd
    have hdx_sub : ∀ z : ℂ, dx (fun w => magB U w - h) z = dx (magB U) z := fun z => by
      have hd := (hB_cd.differentiable (by norm_num)).differentiableAt (x := z)
      rw [show (fun w => magB U w - h) = fun w => magB U w + (-h) by funext w; ring,
          dx_add hd (differentiableAt_const _),
          show dx (fun _ : ℂ => -h) z = 0 by unfold dx; simp, add_zero]
    simp_rw [hdx_sub] at hibp
    have h1 : (∫ z in unitDisk, (-(covY U z * starRingEnd ℂ (U.1 z)).im * φ z + (magB U z - h) * dx φ z)) =
        (∫ z in unitDisk, -(covY U z * starRingEnd ℂ (U.1 z)).im * φ z) +
        (∫ z in unitDisk, (magB U z - h) * dx φ z) :=
      integral_add (hint_unitDisk_of_cont (hJ_c.neg.mul hφ.continuous))
        (hint_unitDisk_of_cont ((hB_cd.continuous.sub (continuous_const (y := h))).mul (cont_dx_of_contDiff hφ)))
    have h2 : (∫ z in unitDisk, ((magB U z - h) * dx φ z + dx (magB U) z * φ z)) =
        (∫ z in unitDisk, (magB U z - h) * dx φ z) +
        (∫ z in unitDisk, dx (magB U) z * φ z) :=
      integral_add (hint_unitDisk_of_cont ((hB_cd.continuous.sub (continuous_const (y := h))).mul (cont_dx_of_contDiff hφ)))
        (hint_unitDisk_of_cont ((cont_dx_of_contDiff hB_cd).mul hφ.continuous))
    have h3 : (∫ z in unitDisk, (dx (magB U) z * φ z + (covY U z * starRingEnd ℂ (U.1 z)).im * φ z)) =
        (∫ z in unitDisk, dx (magB U) z * φ z) +
        (∫ z in unitDisk, (covY U z * starRingEnd ℂ (U.1 z)).im * φ z) :=
      integral_add (hint_unitDisk_of_cont ((cont_dx_of_contDiff hB_cd).mul hφ.continuous))
        (hint_unitDisk_of_cont (hJ_c.mul hφ.continuous))
    have hneg : (∫ z in unitDisk, -(covY U z * starRingEnd ℂ (U.1 z)).im * φ z) =
        -(∫ z in unitDisk, (covY U z * starRingEnd ℂ (U.1 z)).im * φ z) := by
      rw [← integral_neg]; congr 1; funext z; ring
    have heq_sum : ∫ z in unitDisk, (dx (magB U) z + (covY U z * starRingEnd ℂ (U.1 z)).im) * φ z =
        ∫ z in unitDisk, (dx (magB U) z * φ z + (covY U z * starRingEnd ℂ (U.1 z)).im * φ z) := by
      congr 1; funext z; ring
    rw [heq_sum, h3]; linarith
  intro z hz
  have h0 := fund_lemma_unitDisk ((cont_dx_of_contDiff hB_cd).add hJ_c).continuousOn horth z hz
  change dx (magB U) z + (covY U z * starRingEnd ℂ (U.1 z)).im = 0 at h0
  linarith

lemma magB_dy_eq {K h : ℝ} {U : Field} (hmin : minimF K h U) :
    ∀ z ∈ unitDisk, dy (magB U) z = (covX U z * starRingEnd ℂ (U.1 z)).im := by
  have hU := hmin.1
  have hB_cd : ContDiff ℝ 1 (magB U) := contDiff_magB hU
  have hJ_c : Continuous (fun z => (covX U z * starRingEnd ℂ (U.1 z)).im) :=
    Complex.continuous_im.comp ((cont_covX hU).mul (Complex.continuous_conj.comp hU.1.continuous))
  have horth : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → (∀ z : ℂ, z ∉ unitDisk → φ z = 0) →
      ∫ z in unitDisk, (dy (magB U) z - (covX U z * starRingEnd ℂ (U.1 z)).im) * φ z = 0 := by
    intro φ hφ hsupp
    have hbd : ∀ z ∈ frontier unitDisk, φ z = 0 := fun z hz => hsupp z (by
      rw [unitDisk_frontier, mem_sphere_zero_iff_norm] at hz
      simp [unitDisk, hz])
    have hz := firstVarG_eq_zero_of_c1 (R := 1) (by norm_num) hmin (Φ := (fun _ => 0, φ, fun _ => 0))
      contDiff_const hφ contDiff_const (fun _ _ => rfl)
      (fun z hz => hsupp z (by simp [unitDisk]; linarith)) (fun _ _ => rfl)
    have hrew : firstVarG K h U (fun _ => 0, φ, fun _ => 0) =
        ∫ z in unitDisk, (-(covX U z * starRingEnd ℂ (U.1 z)).im * φ z - (magB U z - h) * dy φ z) := by
      unfold firstVarG; refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z _ => ?_
      unfold firstVarIntegrand dCovX dCovY magB dxC dyC dx dy
      simp only [deriv_const, sub_zero, zero_sub, map_zero,
        mul_zero, Complex.zero_re, zero_add, add_zero, map_neg, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hrew] at hz
    have hibp := ibp_dy_unitDisk_zero (f := fun z => magB U z - h) (g := φ) (hB_cd.sub contDiff_const) hφ hbd
    have hdy_sub : ∀ z : ℂ, dy (fun w => magB U w - h) z = dy (magB U) z := fun z => by
      have hd := (hB_cd.differentiable (by norm_num)).differentiableAt (x := z)
      rw [show (fun w => magB U w - h) = fun w => magB U w + (-h) by funext w; ring,
          dy_add hd (differentiableAt_const _),
          show dy (fun _ : ℂ => -h) z = 0 by unfold dy; simp, add_zero]
    simp_rw [hdy_sub] at hibp
    have h1 : (∫ z in unitDisk, (-(covX U z * starRingEnd ℂ (U.1 z)).im * φ z - (magB U z - h) * dy φ z)) =
        (∫ z in unitDisk, -(covX U z * starRingEnd ℂ (U.1 z)).im * φ z) -
        (∫ z in unitDisk, (magB U z - h) * dy φ z) :=
      integral_sub (hint_unitDisk_of_cont (hJ_c.neg.mul hφ.continuous))
        (hint_unitDisk_of_cont ((hB_cd.continuous.sub (continuous_const (y := h))).mul (cont_dy_of_contDiff hφ)))
    have h2 : (∫ z in unitDisk, ((magB U z - h) * dy φ z + dy (magB U) z * φ z)) =
        (∫ z in unitDisk, (magB U z - h) * dy φ z) +
        (∫ z in unitDisk, dy (magB U) z * φ z) :=
      integral_add (hint_unitDisk_of_cont ((hB_cd.continuous.sub (continuous_const (y := h))).mul (cont_dy_of_contDiff hφ)))
        (hint_unitDisk_of_cont ((cont_dy_of_contDiff hB_cd).mul hφ.continuous))
    have h3 : (∫ z in unitDisk, (dy (magB U) z * φ z - (covX U z * starRingEnd ℂ (U.1 z)).im * φ z)) =
        (∫ z in unitDisk, dy (magB U) z * φ z) -
        (∫ z in unitDisk, (covX U z * starRingEnd ℂ (U.1 z)).im * φ z) :=
      integral_sub (hint_unitDisk_of_cont ((cont_dy_of_contDiff hB_cd).mul hφ.continuous))
        (hint_unitDisk_of_cont (hJ_c.mul hφ.continuous))
    have hneg : (∫ z in unitDisk, -(covX U z * starRingEnd ℂ (U.1 z)).im * φ z) =
        -(∫ z in unitDisk, (covX U z * starRingEnd ℂ (U.1 z)).im * φ z) := by
      rw [← integral_neg]; congr 1; funext z; ring
    have heq_sum : ∫ z in unitDisk, (dy (magB U) z - (covX U z * starRingEnd ℂ (U.1 z)).im) * φ z =
        ∫ z in unitDisk, (dy (magB U) z * φ z - (covX U z * starRingEnd ℂ (U.1 z)).im * φ z) := by
      congr 1; funext z; ring
    rw [heq_sum, h3]; linarith
  intro z hz
  have h0 := fund_lemma_unitDisk ((cont_dy_of_contDiff hB_cd).sub hJ_c).continuousOn horth z hz
  change dy (magB U) z - (covX U z * starRingEnd ℂ (U.1 z)).im = 0 at h0
  linarith

lemma magB_bdry_eq {K h : ℝ} {U : Field} (hmin : minimF K h U) :
    ∀ z ∈ frontier unitDisk, magB U z = h := by
  have hU := hmin.1
  have hB_cd : ContDiff ℝ 1 (magB U) := contDiff_magB hU
  have hJx_c : Continuous (fun z => (covX U z * starRingEnd ℂ (U.1 z)).im) :=
    Complex.continuous_im.comp ((cont_covX hU).mul (Complex.continuous_conj.comp hU.1.continuous))
  have hJy_c : Continuous (fun z => (covY U z * starRingEnd ℂ (U.1 z)).im) :=
    Complex.continuous_im.comp ((cont_covY hU).mul (Complex.continuous_conj.comp hU.1.continuous))
  set g : ℂ → ℝ := fun z => cutR (z.re ^ 2 + z.im ^ 2) * (magB U z - h)
  have hg_cd : ContDiff ℝ 1 g :=
    (cutR_contDiff.comp ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).mul
      (hB_cd.sub contDiff_const)
  set φ₁ : ℂ → ℝ := fun z => -z.im * g z
  set φ₂ : ℂ → ℝ := fun z => z.re * g z
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := Complex.imCLM.contDiff.neg.mul hg_cd
  have hφ₂_cd : ContDiff ℝ 1 φ₂ := Complex.reCLM.contDiff.mul hg_cd
  have hφ₁_supp : ∀ z : ℂ, 2 < ‖z‖ → φ₁ z = 0 := fun z hz => by
    have : cutR (z.re ^ 2 + z.im ^ 2) = 0 := by
      rw [← norm_sq_eq_re_im]; exact cutR_eq_zero (by nlinarith [norm_nonneg z])
    simp [φ₁, g, this]
  have hφ₂_supp : ∀ z : ℂ, 2 < ‖z‖ → φ₂ z = 0 := fun z hz => by
    have : cutR (z.re ^ 2 + z.im ^ 2) = 0 := by
      rw [← norm_sq_eq_re_im]; exact cutR_eq_zero (by nlinarith [norm_nonneg z])
    simp [φ₂, g, this]
  have hz := firstVarG_eq_zero_of_c1 (R := 2) (by norm_num) hmin (Φ := (fun _ => 0, φ₁, φ₂))
    contDiff_const hφ₁_cd hφ₂_cd (fun _ _ => rfl) hφ₁_supp hφ₂_supp
  have hdx_sub : ∀ z : ℂ, dx (fun w => magB U w - h) z = dx (magB U) z := fun z => by
    have hd := (hB_cd.differentiable (by norm_num)).differentiableAt (x := z)
    rw [show (fun w => magB U w - h) = fun w => magB U w + (-h) by funext w; ring,
        dx_add hd (differentiableAt_const _), show dx (fun _ : ℂ => -h) z = 0 by unfold dx; simp, add_zero]
  have hdy_sub : ∀ z : ℂ, dy (fun w => magB U w - h) z = dy (magB U) z := fun z => by
    have hd := (hB_cd.differentiable (by norm_num)).differentiableAt (x := z)
    rw [show (fun w => magB U w - h) = fun w => magB U w + (-h) by funext w; ring,
        dy_add hd (differentiableAt_const _), show dy (fun _ : ℂ => -h) z = 0 by unfold dy; simp, add_zero]
  have hibp_x := ibp_dx_unitDisk (f := fun z => magB U z - h) (g := φ₂) (hB_cd.sub contDiff_const) hφ₂_cd
  have hibp_y := ibp_dy_unitDisk (f := fun z => magB U z - h) (g := φ₁) (hB_cd.sub contDiff_const) hφ₁_cd
  simp_rw [hdx_sub] at hibp_x; simp_rw [hdy_sub] at hibp_y
  have hrew : firstVarG K h U (fun _ => 0, φ₁, φ₂) =
      (∫ z in unitDisk, ((magB U z - h) * dx φ₂ z + dx (magB U) z * φ₂ z)) -
      (∫ z in unitDisk, ((magB U z - h) * dy φ₁ z + dy (magB U) z * φ₁ z)) := by
    have hsplit : firstVarG K h U (fun _ => 0, φ₁, φ₂) =
        ∫ z in unitDisk, (((magB U z - h) * dx φ₂ z + dx (magB U) z * φ₂ z) -
          ((magB U z - h) * dy φ₁ z + dy (magB U) z * φ₁ z)) := by
      unfold firstVarG; refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z hzd => ?_
      rw [magB_dx_eq hmin z hzd, magB_dy_eq hmin z hzd]
      unfold firstVarIntegrand dCovX dCovY magB dxC dyC dx dy
      simp only [deriv_const, sub_zero, zero_sub, map_zero,
        mul_zero, Complex.zero_re, zero_add, add_zero, map_neg, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hsplit]
    exact integral_sub
      (hint_unitDisk_of_cont (((hB_cd.continuous.sub continuous_const).mul (cont_dx_of_contDiff hφ₂_cd)).add
        ((cont_dx_of_contDiff hB_cd).mul hφ₂_cd.continuous)))
      (hint_unitDisk_of_cont (((hB_cd.continuous.sub continuous_const).mul (cont_dy_of_contDiff hφ₁_cd)).add
        ((cont_dy_of_contDiff hB_cd).mul hφ₁_cd.continuous)))
  rw [hrew, hibp_x, hibp_y] at hz
  have hbd_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (magB U (Complex.exp ((θ : ℂ) * Complex.I)) - h) ^ 2 = 0 := by
    have hce : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have h1 := intervalIntegral.integral_sub (μ := volume)
      ((((hB_cd.continuous.sub (continuous_const (y := h))).mul hφ₂_cd.continuous).comp hce).mul Real.continuous_cos |>.intervalIntegrable (0 : ℝ) (2 * Real.pi))
      ((((hB_cd.continuous.sub (continuous_const (y := h))).mul hφ₁_cd.continuous).comp hce).mul Real.continuous_sin |>.intervalIntegrable (0 : ℝ) (2 * Real.pi))
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((magB U (Complex.exp ((θ : ℂ) * Complex.I)) - h) * φ₂ (Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ -
           (magB U (Complex.exp ((θ : ℂ) * Complex.I)) - h) * φ₁ (Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (magB U (Complex.exp ((θ : ℂ) * Complex.I)) - h) ^ 2 := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      set w := Complex.exp ((θ : ℂ) * Complex.I)
      have hre : w.re = Real.cos θ := by dsimp only [w]; rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have him : w.im = Real.sin θ := by dsimp only [w]; rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hr2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [hre, him, Real.cos_sq_add_sin_sq]
      have hsc := Real.cos_sq_add_sin_sq θ
      simp only [φ₁, φ₂, g, hre, him, hsc, cutR_eq_one (le_refl 1), one_mul]
      nlinarith [hsc]
    rw [← h2]; exact h1.trans hz
  have hcont_θ : Continuous (fun θ : ℝ => (magB U (Complex.exp ((θ : ℂ) * Complex.I)) - h) ^ 2) :=
    ((hB_cd.continuous.comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).sub continuous_const).pow 2
  have hzero_θ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), (magB U (Complex.exp ((θ : ℂ) * Complex.I)) - h) ^ 2 = 0 := by
    intro θ hθ; by_contra hne
    have hpos : 0 < (magB U (Complex.exp ((θ : ℂ) * Complex.I)) - h) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hgt := intervalIntegral.integral_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)
      hcont_θ.continuousOn (fun _ _ => sq_nonneg _) ⟨θ, hθ, hpos⟩
    linarith
  intro z hz_fr
  rw [unitDisk_frontier, mem_sphere_zero_iff_norm] at hz_fr
  have hθ_eq : ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Complex.exp ((θ : ℂ) * Complex.I) = z := by
    set a := Complex.arg z
    by_cases ha : 0 ≤ a
    · refine ⟨a, ⟨ha, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_fr, Complex.ofReal_one, one_mul] at this
    · push Not at ha
      refine ⟨a + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
      rw [show ((a + 2 * Real.pi : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_fr, Complex.ofReal_one, one_mul] at this
  obtain ⟨θ, hθ, rfl⟩ := hθ_eq
  have := hzero_θ θ hθ
  nlinarith

/-- Helper: IBP identity for the covariant derivative term on unitDisk. -/
private lemma cov_ibp_eq {K h : ℝ} {U : Field} (hU : okF U) {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    firstVarG K h U (φ, fun _ => 0, fun _ => 0) =
      (∫ z in unitDisk, ((-covXC U (covX U) z - covYC U (covY U) z +
          ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) * starRingEnd ℂ (φ z)).re) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((((Real.cos θ : ℂ) * covX U (Complex.exp ((θ : ℂ) * Complex.I)) +
           (Real.sin θ : ℂ) * covY U (Complex.exp ((θ : ℂ) * Complex.I))) *
          starRingEnd ℂ (φ (Complex.exp ((θ : ℂ) * Complex.I)))).re)) := by
  have hX_cd : ContDiff ℝ 1 (covX U) := contDiff_covX hU
  have hY_cd : ContDiff ℝ 1 (covY U) := contDiff_covY hU
  have hXr_cd : ContDiff ℝ 1 (fun z => (covX U z).re) := Complex.reCLM.contDiff.comp hX_cd
  have hXi_cd : ContDiff ℝ 1 (fun z => (covX U z).im) := Complex.imCLM.contDiff.comp hX_cd
  have hYr_cd : ContDiff ℝ 1 (fun z => (covY U z).re) := Complex.reCLM.contDiff.comp hY_cd
  have hYi_cd : ContDiff ℝ 1 (fun z => (covY U z).im) := Complex.imCLM.contDiff.comp hY_cd
  have hφr_cd : ContDiff ℝ 1 (fun z => (φ z).re) := Complex.reCLM.contDiff.comp hφ
  have hφi_cd : ContDiff ℝ 1 (fun z => (φ z).im) := Complex.imCLM.contDiff.comp hφ
  have hx1 := ibp_dx_unitDisk hXr_cd hφr_cd
  have hx2 := ibp_dx_unitDisk hXi_cd hφi_cd
  have hy1 := ibp_dy_unitDisk hYr_cd hφr_cd
  have hy2 := ibp_dy_unitDisk hYi_cd hφi_cd
  have hc_int_x : ∀ z : ℂ, (covX U z * starRingEnd ℂ (dCovX U (φ, fun _ => 0, fun _ => 0) z)).re =
      ((covX U z).re * dx (fun w => (φ w).re) z + dx (fun w => (covX U w).re) z * (φ z).re) +
      ((covX U z).im * dx (fun w => (φ w).im) z + dx (fun w => (covX U w).im) z * (φ z).im) -
      (covXC U (covX U) z * starRingEnd ℂ (φ z)).re := fun z => by
    have hdφ := (hφ.differentiable (by norm_num)).differentiableAt (x := z)
    have hdX := (hX_cd.differentiable (by norm_num)).differentiableAt (x := z)
    unfold dCovX covXC
    simp only [Complex.ofReal_zero, zero_mul, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
      dxC_re hdφ, dxC_im hdφ, dxC_re hdX, dxC_im hdX, Complex.sub_im]
    ring
  have hc_int_y : ∀ z : ℂ, (covY U z * starRingEnd ℂ (dCovY U (φ, fun _ => 0, fun _ => 0) z)).re =
      ((covY U z).re * dy (fun w => (φ w).re) z + dy (fun w => (covY U w).re) z * (φ z).re) +
      ((covY U z).im * dy (fun w => (φ w).im) z + dy (fun w => (covY U w).im) z * (φ z).im) -
      (covYC U (covY U) z * starRingEnd ℂ (φ z)).re := fun z => by
    have hdφ := (hφ.differentiable (by norm_num)).differentiableAt (x := z)
    have hdY := (hY_cd.differentiable (by norm_num)).differentiableAt (x := z)
    unfold dCovY covYC
    simp only [Complex.ofReal_zero, zero_mul, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
      dyC_re hdφ, dyC_im hdφ, dyC_re hdY, dyC_im hdY, Complex.sub_im]
    ring
  have hB0 : ∀ z : ℂ, magB (fun _ => 0, fun _ => 0, fun _ => 0) z = 0 := fun z => by unfold magB dx dy; simp
  have hcovXc_c : Continuous (covXC U (covX U)) :=
    (cont_dxC_of_contDiff hX_cd).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul hX_cd.continuous)
  have hcovYc_c : Continuous (covYC U (covY U)) :=
    (cont_dyC_of_contDiff hY_cd).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul hY_cd.continuous)
  have hpot_c : Continuous (fun z => ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul ((hU.1.continuous.norm.pow 2).sub continuous_const))).mul hU.1.continuous
  have hrew : ∀ z : ℂ, firstVarIntegrand K h U (φ, fun _ => 0, fun _ => 0) z =
      (((covX U z).re * dx (fun w => (φ w).re) z + dx (fun w => (covX U w).re) z * (φ z).re) +
       ((covX U z).im * dx (fun w => (φ w).im) z + dx (fun w => (covX U w).im) z * (φ z).im) +
       ((covY U z).re * dy (fun w => (φ w).re) z + dy (fun w => (covY U w).re) z * (φ z).re) +
       ((covY U z).im * dy (fun w => (φ w).im) z + dy (fun w => (covY U w).im) z * (φ z).im)) +
      ((-covXC U (covX U) z - covYC U (covY U) z +
        ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) * starRingEnd ℂ (φ z)).re := fun z => by
    unfold firstVarIntegrand
    rw [hc_int_x z, hc_int_y z, show magB (φ, fun _ => 0, fun _ => 0) z = 0 by unfold magB dx dy; simp,
        mul_zero, add_zero]
    rw [show (-covXC U (covX U) z - covYC U (covY U) z + ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) * starRingEnd ℂ (φ z) =
      -(covXC U (covX U) z * starRingEnd ℂ (φ z)) - (covYC U (covY U) z * starRingEnd ℂ (φ z)) +
      ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * (U.1 z * starRingEnd ℂ (φ z)) by ring]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul]
    ring
  unfold firstVarG; simp_rw [hrew]
  set ix1 : ℂ → ℝ := fun z => (covX U z).re * dx (fun w => (φ w).re) z + dx (fun w => (covX U w).re) z * (φ z).re
  set ix2 : ℂ → ℝ := fun z => (covX U z).im * dx (fun w => (φ w).im) z + dx (fun w => (covX U w).im) z * (φ z).im
  set iy1 : ℂ → ℝ := fun z => (covY U z).re * dy (fun w => (φ w).re) z + dy (fun w => (covY U w).re) z * (φ z).re
  set iy2 : ℂ → ℝ := fun z => (covY U z).im * dy (fun w => (φ w).im) z + dy (fun w => (covY U w).im) z * (φ z).im
  set ip : ℂ → ℝ := fun z => ((-covXC U (covX U) z - covYC U (covY U) z + ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) * starRingEnd ℂ (φ z)).re
  have hi_x1 : IntegrableOn ix1 unitDisk volume :=
    hint_unitDisk_of_cont ((hXr_cd.continuous.mul (cont_dx_of_contDiff hφr_cd)).add ((cont_dx_of_contDiff hXr_cd).mul hφr_cd.continuous))
  have hi_x2 : IntegrableOn ix2 unitDisk volume :=
    hint_unitDisk_of_cont ((hXi_cd.continuous.mul (cont_dx_of_contDiff hφi_cd)).add ((cont_dx_of_contDiff hXi_cd).mul hφi_cd.continuous))
  have hi_y1 : IntegrableOn iy1 unitDisk volume :=
    hint_unitDisk_of_cont ((hYr_cd.continuous.mul (cont_dy_of_contDiff hφr_cd)).add ((cont_dy_of_contDiff hYr_cd).mul hφr_cd.continuous))
  have hi_y2 : IntegrableOn iy2 unitDisk volume :=
    hint_unitDisk_of_cont ((hYi_cd.continuous.mul (cont_dy_of_contDiff hφi_cd)).add ((cont_dy_of_contDiff hYi_cd).mul hφi_cd.continuous))
  have hi_p : IntegrableOn ip unitDisk volume :=
    hint_unitDisk_of_cont (Complex.continuous_re.comp (((hcovXc_c.neg.sub hcovYc_c).add hpot_c).mul (Complex.continuous_conj.comp hφ.continuous)))
  have hsplit_all : ∫ z in unitDisk, (ix1 z + ix2 z + iy1 z + iy2 z + ip z) =
      (∫ z in unitDisk, ix1 z) + (∫ z in unitDisk, ix2 z) + (∫ z in unitDisk, iy1 z) +
      (∫ z in unitDisk, iy2 z) + (∫ z in unitDisk, ip z) := by
    have s1 : (∫ z in unitDisk, ((ix1 z + ix2 z + iy1 z + iy2 z) + ip z)) =
        (∫ z in unitDisk, (ix1 z + ix2 z + iy1 z + iy2 z)) + (∫ z in unitDisk, ip z) :=
      integral_add (((hi_x1.add hi_x2).add hi_y1).add hi_y2) hi_p
    have s2 : (∫ z in unitDisk, ((ix1 z + ix2 z + iy1 z) + iy2 z)) =
        (∫ z in unitDisk, (ix1 z + ix2 z + iy1 z)) + (∫ z in unitDisk, iy2 z) :=
      integral_add ((hi_x1.add hi_x2).add hi_y1) hi_y2
    have s3 : (∫ z in unitDisk, ((ix1 z + ix2 z) + iy1 z)) =
        (∫ z in unitDisk, (ix1 z + ix2 z)) + (∫ z in unitDisk, iy1 z) :=
      integral_add (hi_x1.add hi_x2) hi_y1
    have s4 : (∫ z in unitDisk, (ix1 z + ix2 z)) =
        (∫ z in unitDisk, ix1 z) + (∫ z in unitDisk, ix2 z) :=
      integral_add hi_x1 hi_x2
    linarith
  change ∫ z in unitDisk, (ix1 z + ix2 z + iy1 z + iy2 z + ip z) = _
  rw [hsplit_all, hx1, hx2, hy1, hy2]
  have hc_bx1 : Continuous (fun θ : ℝ => (covX U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.cos θ) :=
    ((hXr_cd.continuous.mul hφr_cd.continuous).comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).mul Real.continuous_cos
  have hc_bx2 : Continuous (fun θ : ℝ => (covX U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.cos θ) :=
    ((hXi_cd.continuous.mul hφi_cd.continuous).comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).mul Real.continuous_cos
  have hc_by1 : Continuous (fun θ : ℝ => (covY U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.sin θ) :=
    ((hYr_cd.continuous.mul hφr_cd.continuous).comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).mul Real.continuous_sin
  have hc_by2 : Continuous (fun θ : ℝ => (covY U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.sin θ) :=
    ((hYi_cd.continuous.mul hφi_cd.continuous).comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).mul Real.continuous_sin
  have hb_sum : (∫ θ in (0 : ℝ)..(2 * Real.pi), (covX U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.cos θ) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (covX U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.cos θ) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (covY U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.sin θ) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (covY U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.sin θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((((Real.cos θ : ℂ) * covX U (Complex.exp ((θ : ℂ) * Complex.I)) +
           (Real.sin θ : ℂ) * covY U (Complex.exp ((θ : ℂ) * Complex.I))) *
          starRingEnd ℂ (φ (Complex.exp ((θ : ℂ) * Complex.I)))).re) := by
    have hb1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((covX U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.cos θ +
          (covX U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.cos θ)) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (covX U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.cos θ) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (covX U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.cos θ) :=
      intervalIntegral.integral_add (hc_bx1.intervalIntegrable _ _) (hc_bx2.intervalIntegrable _ _)
    have hb2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), (((covX U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.cos θ +
          (covX U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.cos θ) +
          (covY U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.sin θ)) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((covX U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.cos θ +
          (covX U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.cos θ)) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (covY U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.sin θ) :=
      intervalIntegral.integral_add ((hc_bx1.add hc_bx2).intervalIntegrable _ _) (hc_by1.intervalIntegrable _ _)
    have hb3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((((covX U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.cos θ +
          (covX U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.cos θ) +
          (covY U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.sin θ) +
          (covY U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.sin θ)) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (((covX U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.cos θ +
          (covX U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.cos θ) +
          (covY U (Complex.exp ((θ : ℂ) * Complex.I))).re * (φ (Complex.exp ((θ : ℂ) * Complex.I))).re * Real.sin θ)) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (covY U (Complex.exp ((θ : ℂ) * Complex.I))).im * (φ (Complex.exp ((θ : ℂ) * Complex.I))).im * Real.sin θ) :=
      intervalIntegral.integral_add (((hc_bx1.add hc_bx2).add hc_by1).intervalIntegrable _ _) (hc_by2.intervalIntegrable _ _)
    rw [← hb1, ← hb2, ← hb3]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  linarith

lemma cov_lap_eq {K h : ℝ} {U : Field} (hmin : minimF K h U) :
    ∀ z ∈ unitDisk, covXC U (covX U) z + covYC U (covY U) z =
      ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z := by
  have hU := hmin.1
  set E : ℂ → ℂ := fun z => -covXC U (covX U) z - covYC U (covY U) z +
    ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z
  have hE_c : Continuous E := by
    have hX_cd := contDiff_covX hU; have hY_cd := contDiff_covY hU
    have h1 : Continuous (covXC U (covX U)) :=
      (cont_dxC_of_contDiff hX_cd).sub (((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul hX_cd.continuous)
    have h2 : Continuous (covYC U (covY U)) :=
      (cont_dyC_of_contDiff hY_cd).sub (((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul hY_cd.continuous)
    have h3 : Continuous (fun z => ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul ((hU.1.continuous.norm.pow 2).sub continuous_const))).mul hU.1.continuous
    exact (h1.neg.sub h2).add h3
  have hre : ∀ z ∈ unitDisk, (E z).re = 0 := fund_lemma_unitDisk (Complex.continuous_re.comp hE_c).continuousOn fun ψ hψ hsupp => by
    have hψC : ContDiff ℝ 1 (fun z => (ψ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
    have hz := firstVarG_eq_zero_of_c1 (R := 1) (by norm_num) hmin (Φ := (fun z => (ψ z : ℂ), fun _ => 0, fun _ => 0))
      hψC contDiff_const contDiff_const
      (fun z hz => by simp [hsupp z (by simp [unitDisk]; linarith)]) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [cov_ibp_eq hU hψC] at hz
    have hbd : ∀ θ : ℝ, ψ (Complex.exp ((θ : ℂ) * Complex.I)) = 0 := fun θ => hsupp _ (by
      simp [unitDisk, Complex.norm_exp_ofReal_mul_I])
    simp only [hbd, Complex.ofReal_zero, map_zero, mul_zero, Complex.zero_re,
      intervalIntegral.integral_zero, add_zero] at hz
    simpa [E] using hz
  have him : ∀ z ∈ unitDisk, (E z).im = 0 := fund_lemma_unitDisk (Complex.continuous_im.comp hE_c).continuousOn fun ψ hψ hsupp => by
    have hψC : ContDiff ℝ 1 (fun z => Complex.I * (ψ z : ℂ)) := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ)
    have hz := firstVarG_eq_zero_of_c1 (R := 1) (by norm_num) hmin (Φ := (fun z => Complex.I * (ψ z : ℂ), fun _ => 0, fun _ => 0))
      hψC contDiff_const contDiff_const
      (fun z hz => by simp [hsupp z (by simp [unitDisk]; linarith)]) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [cov_ibp_eq hU hψC] at hz
    have hbd : ∀ θ : ℝ, ψ (Complex.exp ((θ : ℂ) * Complex.I)) = 0 := fun θ => hsupp _ (by
      simp [unitDisk, Complex.norm_exp_ofReal_mul_I])
    simp only [hbd, Complex.ofReal_zero, mul_zero, map_zero, Complex.zero_re,
      intervalIntegral.integral_zero, add_zero] at hz
    have heq : ∫ z in unitDisk, (E z * starRingEnd ℂ (Complex.I * (ψ z : ℂ))).re =
        ∫ z in unitDisk, (E z).im * ψ z := by
      refine setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z _ => ?_
      simp [Complex.mul_re]
    rw [heq] at hz; exact hz
  intro z hz
  have hEz : E z = 0 := Complex.ext (hre z hz) (him z hz)
  have : covXC U (covX U) z + covYC U (covY U) z - ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z = -E z := by
    unfold E; ring
  rw [hEz, neg_zero] at this
  exact sub_eq_zero.1 this

lemma cov_bdry_eq {K h : ℝ} {U : Field} (hmin : minimF K h U) :
    ∀ z ∈ frontier unitDisk, (z.re : ℂ) * covX U z + (z.im : ℂ) * covY U z = 0 := by
  have hU := hmin.1
  set φ : ℂ → ℂ := fun z =>
    ((cutR (z.re ^ 2 + z.im ^ 2) : ℝ) : ℂ) * ((z.re : ℂ) * covX U z + (z.im : ℂ) * covY U z)
  have hφ_cd : ContDiff ℝ 1 φ :=
    (Complex.ofRealCLM.contDiff.comp (cutR_contDiff.comp ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)))).mul
      (((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul (contDiff_covX hU)).add
       ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul (contDiff_covY hU)))
  have hφ_supp : ∀ z : ℂ, 2 < ‖z‖ → φ z = 0 := fun z hz => by
    have : cutR (z.re ^ 2 + z.im ^ 2) = 0 := by
      rw [← norm_sq_eq_re_im]; exact cutR_eq_zero (by nlinarith [norm_nonneg z])
    simp [φ, this]
  have hz := firstVarG_eq_zero_of_c1 (R := 2) (by norm_num) hmin (Φ := (φ, fun _ => 0, fun _ => 0))
    hφ_cd contDiff_const contDiff_const hφ_supp (fun _ _ => rfl) (fun _ _ => rfl)
  rw [cov_ibp_eq hU hφ_cd] at hz
  have hint0 : ∫ z in unitDisk, ((-covXC U (covX U) z - covYC U (covY U) z +
      ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) * starRingEnd ℂ (φ z)).re = 0 := by
    have heq : EqOn (fun z => ((-covXC U (covX U) z - covYC U (covY U) z +
        ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) * starRingEnd ℂ (φ z)).re) (fun _ => 0) unitDisk := fun z hzd => by
      have hlap := cov_lap_eq hmin z hzd
      have : -covXC U (covX U) z - covYC U (covY U) z + ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z = 0 := by
        rw [← hlap]; ring
      dsimp only
      rw [this, zero_mul, Complex.zero_re]
    rw [setIntegral_congr_fun unitDisk_isOpen.measurableSet heq]; simp
  rw [hint0, zero_add] at hz
  set fn : ℝ → ℝ := fun θ => ‖(Real.cos θ : ℂ) * covX U (Complex.exp ((θ : ℂ) * Complex.I)) +
      (Real.sin θ : ℂ) * covY U (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
  have hfn_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((((Real.cos θ : ℂ) * covX U (Complex.exp ((θ : ℂ) * Complex.I)) +
         (Real.sin θ : ℂ) * covY U (Complex.exp ((θ : ℂ) * Complex.I))) *
        starRingEnd ℂ (φ (Complex.exp ((θ : ℂ) * Complex.I)))).re) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), fn θ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    set w := Complex.exp ((θ : ℂ) * Complex.I)
    have hre : w.re = Real.cos θ := by dsimp only [w]; rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : w.im = Real.sin θ := by dsimp only [w]; rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hr2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [hre, him, Real.cos_sq_add_sin_sq]
    have hc1 : cutR (w.re ^ 2 + w.im ^ 2) = 1 := by rw [hr2]; exact cutR_eq_one (le_refl 1)
    have hφw : φ w = (Real.cos θ : ℂ) * covX U w + (Real.sin θ : ℂ) * covY U w := by
      unfold φ; rw [hc1, Complex.ofReal_one, one_mul, hre, him]
    change (((Real.cos θ : ℂ) * covX U w + (Real.sin θ : ℂ) * covY U w) * starRingEnd ℂ (φ w)).re =
      ‖(Real.cos θ : ℂ) * covX U w + (Real.sin θ : ℂ) * covY U w‖ ^ 2
    rw [hφw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hfn_eq] at hz
  have hfn_c : Continuous fn :=
    (((Complex.continuous_ofReal.comp Real.continuous_cos).mul
      ((cont_covX hU).comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).add
     ((Complex.continuous_ofReal.comp Real.continuous_sin).mul
      ((cont_covY hU).comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))))).norm.pow 2
  have hzero_θ : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), fn θ = 0 := by
    intro θ hθ; by_contra hne
    have hpos : 0 < fn θ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have := intervalIntegral.integral_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)
      hfn_c.continuousOn (fun _ _ => sq_nonneg _) ⟨θ, hθ, hpos⟩
    linarith
  intro z hz_fr
  rw [unitDisk_frontier, mem_sphere_zero_iff_norm] at hz_fr
  have hθ_eq : ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Complex.exp ((θ : ℂ) * Complex.I) = z := by
    set a := Complex.arg z
    by_cases ha : 0 ≤ a
    · refine ⟨a, ⟨ha, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_fr, Complex.ofReal_one, one_mul] at this
    · push Not at ha
      refine ⟨a + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
      rw [show ((a + 2 * Real.pi : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_fr, Complex.ofReal_one, one_mul] at this
  obtain ⟨θ, hθ, rfl⟩ := hθ_eq
  have hre : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hre, him]
  have h0 := hzero_θ θ hθ
  change ‖(Real.cos θ : ℂ) * covX U (Complex.exp ((θ : ℂ) * Complex.I)) +
      (Real.sin θ : ℂ) * covY U (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 = 0 at h0
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)

/-- Exact identity for ‖U.1‖^2 Laplacian on unitDisk (feeds into Blowup via identity theorem!). -/
lemma normSq_pde {K h : ℝ} {U : Field} (hmin : minimF K h U) :
    ∀ z ∈ unitDisk,
      (1 / 2 : ℝ) * (dx (dx (fun w => ‖U.1 w‖ ^ 2)) z + dy (dy (fun w => ‖U.1 w‖ ^ 2)) z) =
        ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * ‖U.1 z‖ ^ 2 := by
  have hU := hmin.1
  have hX_d : ∀ z : ℂ, DifferentiableAt ℝ (covX U) z := fun z =>
    ((contDiff_covX hU).differentiable (by norm_num)).differentiableAt
  have hY_d : ∀ z : ℂ, DifferentiableAt ℝ (covY U) z := fun z =>
    ((contDiff_covY hU).differentiable (by norm_num)).differentiableAt
  have hU_d : ∀ z : ℂ, DifferentiableAt ℝ U.1 z := fun z =>
    (hU.1.differentiable (by simp)).differentiableAt
  have hdx_s : dx (fun w => ‖U.1 w‖ ^ 2) = fun w => 2 * (covX U w * starRingEnd ℂ (U.1 w)).re := by
    funext w
    have hre_d : DifferentiableAt ℝ (fun z => (U.1 z).re) w := Complex.reCLM.differentiableAt.comp w (hU_d w)
    have him_d : DifferentiableAt ℝ (fun z => (U.1 z).im) w := Complex.imCLM.differentiableAt.comp w (hU_d w)
    rw [show (fun z => ‖U.1 z‖ ^ 2) = fun z => (U.1 z).re * (U.1 z).re + (U.1 z).im * (U.1 z).im from
        funext fun z => by rw [norm_sq_eq_re_im, sq, sq],
        dx_add (f := fun z => (U.1 z).re * (U.1 z).re) (g := fun z => (U.1 z).im * (U.1 z).im) (hre_d.mul hre_d) (him_d.mul him_d),
        dx_mul hre_d hre_d, dx_mul him_d him_d]
    unfold covX
    change _ = 2 * ((dxC U.1 w - Complex.I * (U.2.1 w : ℂ) * U.1 w) * starRingEnd ℂ (U.1 w)).re
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      dxC_re (hU_d w), dxC_im (hU_d w)]
    ring
  have hdy_s : dy (fun w => ‖U.1 w‖ ^ 2) = fun w => 2 * (covY U w * starRingEnd ℂ (U.1 w)).re := by
    funext w
    have hre_d : DifferentiableAt ℝ (fun z => (U.1 z).re) w := Complex.reCLM.differentiableAt.comp w (hU_d w)
    have him_d : DifferentiableAt ℝ (fun z => (U.1 z).im) w := Complex.imCLM.differentiableAt.comp w (hU_d w)
    rw [show (fun z => ‖U.1 z‖ ^ 2) = fun z => (U.1 z).re * (U.1 z).re + (U.1 z).im * (U.1 z).im from
        funext fun z => by rw [norm_sq_eq_re_im, sq, sq],
        dy_add (f := fun z => (U.1 z).re * (U.1 z).re) (g := fun z => (U.1 z).im * (U.1 z).im) (hre_d.mul hre_d) (him_d.mul him_d),
        dy_mul hre_d hre_d, dy_mul him_d him_d]
    unfold covY
    change _ = 2 * ((dyC U.1 w - Complex.I * (U.2.2 w : ℂ) * U.1 w) * starRingEnd ℂ (U.1 w)).re
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      dyC_re (hU_d w), dyC_im (hU_d w)]
    ring
  intro z hz
  rw [hdx_s, hdy_s]
  have hd_cx : DifferentiableAt ℝ (fun w => (covX U w * starRingEnd ℂ (U.1 w)).re) z :=
    Complex.reCLM.differentiableAt.comp z ((hX_d z).mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z (hU_d z)))
  have hd_cy : DifferentiableAt ℝ (fun w => (covY U w * starRingEnd ℂ (U.1 w)).re) z :=
    Complex.reCLM.differentiableAt.comp z ((hY_d z).mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z (hU_d z)))
  have h2x : dx (fun w => 2 * (covX U w * starRingEnd ℂ (U.1 w)).re) z =
      2 * (‖covX U z‖ ^ 2 + (covXC U (covX U) z * starRingEnd ℂ (U.1 z)).re) := by
    rw [dx_mul (differentiableAt_const (2 : ℝ)) hd_cx,
        show dx (fun _ : ℂ => (2 : ℝ)) z = 0 by unfold dx; simp, zero_mul, zero_add]
    congr 1
    have hXr : DifferentiableAt ℝ (fun w => (covX U w).re) z := Complex.reCLM.differentiableAt.comp z (hX_d z)
    have hXi : DifferentiableAt ℝ (fun w => (covX U w).im) z := Complex.imCLM.differentiableAt.comp z (hX_d z)
    have hUr : DifferentiableAt ℝ (fun w => (U.1 w).re) z := Complex.reCLM.differentiableAt.comp z (hU_d z)
    have hUi : DifferentiableAt ℝ (fun w => (U.1 w).im) z := Complex.imCLM.differentiableAt.comp z (hU_d z)
    rw [show (fun w => (covX U w * starRingEnd ℂ (U.1 w)).re) =
        fun w => (covX U w).re * (U.1 w).re + (covX U w).im * (U.1 w).im from
        funext fun w => by simp [Complex.mul_re],
        dx_add (f := fun w => (covX U w).re * (U.1 w).re) (g := fun w => (covX U w).im * (U.1 w).im) (hXr.mul hUr) (hXi.mul hUi),
        dx_mul hXr hUr, dx_mul hXi hUi,
        ← dxC_re (hX_d z), ← dxC_im (hX_d z), ← dxC_re (hU_d z), ← dxC_im (hU_d z),
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hcx_def : covX U z = dxC U.1 z - Complex.I * (U.2.1 z : ℂ) * U.1 z := rfl
    unfold covXC
    rw [hcx_def]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2y : dy (fun w => 2 * (covY U w * starRingEnd ℂ (U.1 w)).re) z =
      2 * (‖covY U z‖ ^ 2 + (covYC U (covY U) z * starRingEnd ℂ (U.1 z)).re) := by
    rw [dy_mul (differentiableAt_const (2 : ℝ)) hd_cy,
        show dy (fun _ : ℂ => (2 : ℝ)) z = 0 by unfold dy; simp, zero_mul, zero_add]
    congr 1
    have hYr : DifferentiableAt ℝ (fun w => (covY U w).re) z := Complex.reCLM.differentiableAt.comp z (hY_d z)
    have hYi : DifferentiableAt ℝ (fun w => (covY U w).im) z := Complex.imCLM.differentiableAt.comp z (hY_d z)
    have hUr : DifferentiableAt ℝ (fun w => (U.1 w).re) z := Complex.reCLM.differentiableAt.comp z (hU_d z)
    have hUi : DifferentiableAt ℝ (fun w => (U.1 w).im) z := Complex.imCLM.differentiableAt.comp z (hU_d z)
    rw [show (fun w => (covY U w * starRingEnd ℂ (U.1 w)).re) =
        fun w => (covY U w).re * (U.1 w).re + (covY U w).im * (U.1 w).im from
        funext fun w => by simp [Complex.mul_re],
        dy_add (f := fun w => (covY U w).re * (U.1 w).re) (g := fun w => (covY U w).im * (U.1 w).im) (hYr.mul hUr) (hYi.mul hUi),
        dy_mul hYr hUr, dy_mul hYi hUi,
        ← dyC_re (hY_d z), ← dyC_im (hY_d z), ← dyC_re (hU_d z), ← dyC_im (hU_d z),
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hcy_def : covY U z = dyC U.1 z - Complex.I * (U.2.2 z : ℂ) * U.1 z := rfl
    unfold covYC
    rw [hcy_def]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h2x, h2y]
  have hlap := cov_lap_eq hmin z hz
  have hsum : (covXC U (covX U) z * starRingEnd ℂ (U.1 z)).re +
      (covYC U (covY U) z * starRingEnd ℂ (U.1 z)).re =
      K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * ‖U.1 z‖ ^ 2 := by
    rw [← Complex.add_re, ← add_mul, hlap, mul_assoc,
        show (U.1 z * starRingEnd ℂ (U.1 z)) = ((‖U.1 z‖ ^ 2 : ℝ) : ℂ) by
          rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]]
    norm_cast
  linarith

end SingleWellRefute
