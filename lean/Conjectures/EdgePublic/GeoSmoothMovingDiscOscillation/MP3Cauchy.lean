import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Interior

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Smooth cutoff on `[0, ∞)`: `0` for `t ≤ 1/9` (`f ≤ 1/3`), `1` for `t ≥ 1/4` (`f ≥ 1/2`), in `[0, 1]`. -/
noncomputable def ampCut (t : ℝ) : ℝ :=
  ramp ((t - 1 / 9) / (1 / 4 - 1 / 9))

lemma contDiff_ampCut : ContDiff ℝ smTop ampCut :=
  contDiff_ramp.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma ampCut_mem_Icc (t : ℝ) : ampCut t ∈ Set.Icc (0 : ℝ) 1 := ramp_mem_Icc _

lemma ampCut_zero_of_le {t : ℝ} (ht : t ≤ 1 / 9) : ampCut t = 0 :=
  ramp_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) (by norm_num))

lemma ampCut_one_of_ge {t : ℝ} (ht : 1 / 4 ≤ t) : ampCut t = 1 :=
  ramp_one_of_ge_one ((le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 4 - 1 / 9)).mpr (by linarith only [ht]))

/-- Cauchy transform of a compactly supported smooth `g : ℂ → ℂ` expressed via `MP2Newton.bsA1/2`:
    `W(z) = (1/(2π)) ∫ g(z - w) * (w̄ / ‖w‖²) dw = (bsA2 g_re - bsA1 g_im) + i (bsA2 g_im + bsA1 g_re)`. -/
noncomputable def cauchyBS (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  let gr : ℂ → ℝ := fun w => (g w).re
  let gi : ℂ → ℝ := fun w => (g w).im
  ((bsA2 gr z - bsA1 gi z : ℝ) : ℂ) + Complex.I * ((bsA2 gi z + bsA1 gr z : ℝ) : ℂ)

lemma contDiff_cauchyBS {g : ℂ → ℂ} (hg : ContDiff ℝ smTop g) (hcs : HasCompactSupport g) :
    ContDiff ℝ smTop (cauchyBS g) := by
  have hr_cd : ContDiff ℝ smTop (fun w => (g w).re) := Complex.reCLM.contDiff.comp hg
  have hi_cd : ContDiff ℝ smTop (fun w => (g w).im) := Complex.imCLM.contDiff.comp hg
  have hr_cs : HasCompactSupport (fun w => (g w).re) := hcs.comp_left Complex.zero_re
  have hi_cs : HasCompactSupport (fun w => (g w).im) := hcs.comp_left Complex.zero_im
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_bsA2 hr_cd hr_cs).sub (contDiff_bsA1 hi_cd hi_cs))).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_bsA2 hi_cd hi_cs).add (contDiff_bsA1 hr_cd hr_cs))))

/-- Fundamental identity: `(∂_x + i ∂_y)(cauchyBS g)(z) = g(z)` for `g ∈ C_c^∞(ℂ)`! -/
lemma dbar_cauchyBS {g : ℂ → ℂ} (hg : ContDiff ℝ smTop g) (hcs : HasCompactSupport g) (z : ℂ) :
    deriv (fun t : ℝ => cauchyBS g (z + (t : ℂ))) 0 +
      Complex.I * deriv (fun t : ℝ => cauchyBS g (z + Complex.I * (t : ℂ))) 0 = g z := by
  let gr : ℂ → ℝ := fun w => (g w).re
  let gi : ℂ → ℝ := fun w => (g w).im
  have hr_cd : ContDiff ℝ smTop gr := Complex.reCLM.contDiff.comp hg
  have hi_cd : ContDiff ℝ smTop gi := Complex.imCLM.contDiff.comp hg
  have hr_cs : HasCompactSupport gr := hcs.comp_left Complex.zero_re
  have hi_cs : HasCompactSupport gi := hcs.comp_left Complex.zero_im
  have hre_cd : ContDiff ℝ smTop (fun w => bsA2 gr w - bsA1 gi w) :=
    (contDiff_bsA2 hr_cd hr_cs).sub (contDiff_bsA1 hi_cd hi_cs)
  have him_cd : ContDiff ℝ smTop (fun w => bsA2 gi w + bsA1 gr w) :=
    (contDiff_bsA2 hi_cd hi_cs).add (contDiff_bsA1 hr_cd hr_cs)
  have hdx_c : deriv (fun t : ℝ => cauchyBS g (z + (t : ℂ))) 0 =
      (dx (fun w => bsA2 gr w - bsA1 gi w) z : ℂ) + Complex.I * (dx (fun w => bsA2 gi w + bsA1 gr w) z : ℂ) := by
    have h1 : HasDerivAt (fun t : ℝ => ((bsA2 gr (z + (t : ℂ)) - bsA1 gi (z + (t : ℂ)) : ℝ) : ℂ))
        (dx (fun w => bsA2 gr w - bsA1 gi w) z : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_x_comp (hre_cd.differentiable smTop_ne_zero z)).congr_deriv (dx_eq_fderiv (hre_cd.differentiable smTop_ne_zero z)).symm)
    have h2 : HasDerivAt (fun t : ℝ => ((bsA2 gi (z + (t : ℂ)) + bsA1 gr (z + (t : ℂ)) : ℝ) : ℂ))
        (dx (fun w => bsA2 gi w + bsA1 gr w) z : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_x_comp (him_cd.differentiable smTop_ne_zero z)).congr_deriv (dx_eq_fderiv (him_cd.differentiable smTop_ne_zero z)).symm)
    exact (h1.add (h2.const_mul Complex.I)).deriv
  have hdy_c : deriv (fun t : ℝ => cauchyBS g (z + Complex.I * (t : ℂ))) 0 =
      (dy (fun w => bsA2 gr w - bsA1 gi w) z : ℂ) + Complex.I * (dy (fun w => bsA2 gi w + bsA1 gr w) z : ℂ) := by
    have h1 : HasDerivAt (fun t : ℝ => ((bsA2 gr (z + Complex.I * (t : ℂ)) - bsA1 gi (z + Complex.I * (t : ℂ)) : ℝ) : ℂ))
        (dy (fun w => bsA2 gr w - bsA1 gi w) z : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_y_comp (hre_cd.differentiable smTop_ne_zero z)).congr_deriv (dy_eq_fderiv (hre_cd.differentiable smTop_ne_zero z)).symm)
    have h2 : HasDerivAt (fun t : ℝ => ((bsA2 gi (z + Complex.I * (t : ℂ)) + bsA1 gr (z + Complex.I * (t : ℂ)) : ℝ) : ℂ))
        (dy (fun w => bsA2 gi w + bsA1 gr w) z : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_y_comp (him_cd.differentiable smTop_ne_zero z)).congr_deriv (dy_eq_fderiv (him_cd.differentiable smTop_ne_zero z)).symm)
    exact (h1.add (h2.const_mul Complex.I)).deriv
  rw [hdx_c, hdy_c]
  have hdx_re : dx (fun w => bsA2 gr w - bsA1 gi w) z = dx (bsA2 gr) z - dx (bsA1 gi) z := by
    dsimp [dx]; exact (((hasDerivAt_x_comp ((contDiff_bsA2 hr_cd hr_cs).differentiable smTop_ne_zero z)).congr_deriv
      (dx_eq_fderiv ((contDiff_bsA2 hr_cd hr_cs).differentiable smTop_ne_zero z)).symm).sub
      ((hasDerivAt_x_comp ((contDiff_bsA1 hi_cd hi_cs).differentiable smTop_ne_zero z)).congr_deriv
        (dx_eq_fderiv ((contDiff_bsA1 hi_cd hi_cs).differentiable smTop_ne_zero z)).symm)).deriv
  have hdy_re : dy (fun w => bsA2 gr w - bsA1 gi w) z = dy (bsA2 gr) z - dy (bsA1 gi) z := by
    dsimp [dy]; exact (((hasDerivAt_y_comp ((contDiff_bsA2 hr_cd hr_cs).differentiable smTop_ne_zero z)).congr_deriv
      (dy_eq_fderiv ((contDiff_bsA2 hr_cd hr_cs).differentiable smTop_ne_zero z)).symm).sub
      ((hasDerivAt_y_comp ((contDiff_bsA1 hi_cd hi_cs).differentiable smTop_ne_zero z)).congr_deriv
        (dy_eq_fderiv ((contDiff_bsA1 hi_cd hi_cs).differentiable smTop_ne_zero z)).symm)).deriv
  have hdx_im : dx (fun w => bsA2 gi w + bsA1 gr w) z = dx (bsA2 gi) z + dx (bsA1 gr) z := by
    dsimp [dx]; exact (((hasDerivAt_x_comp ((contDiff_bsA2 hi_cd hi_cs).differentiable smTop_ne_zero z)).congr_deriv
      (dx_eq_fderiv ((contDiff_bsA2 hi_cd hi_cs).differentiable smTop_ne_zero z)).symm).add
      ((hasDerivAt_x_comp ((contDiff_bsA1 hr_cd hr_cs).differentiable smTop_ne_zero z)).congr_deriv
        (dx_eq_fderiv ((contDiff_bsA1 hr_cd hr_cs).differentiable smTop_ne_zero z)).symm)).deriv
  have hdy_im : dy (fun w => bsA2 gi w + bsA1 gr w) z = dy (bsA2 gi) z + dy (bsA1 gr) z := by
    dsimp [dy]; exact (((hasDerivAt_y_comp ((contDiff_bsA2 hi_cd hi_cs).differentiable smTop_ne_zero z)).congr_deriv
      (dy_eq_fderiv ((contDiff_bsA2 hi_cd hi_cs).differentiable smTop_ne_zero z)).symm).add
      ((hasDerivAt_y_comp ((contDiff_bsA1 hr_cd hr_cs).differentiable smTop_ne_zero z)).congr_deriv
        (dy_eq_fderiv ((contDiff_bsA1 hr_cd hr_cs).differentiable smTop_ne_zero z)).symm)).deriv
  rw [hdx_re, hdy_re, hdx_im, hdy_im]
  have hcr := bsA_curl_eq hr_cd hr_cs z
  have hci := bsA_curl_eq hi_cd hi_cs z
  have hdr := bsA_div_zero hr_cd hr_cs z
  have hdi := bsA_div_zero hi_cd hi_cs z
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp [gr, gi] at hcr hdi; linarith only [hcr, hdi]
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    dsimp [gr, gi] at hci hdr; linarith only [hci, hdr]

/-- `L¹` norm bound on `cauchyBS g` over `ball 0 (1/2)` when `tsupport g ⊆ closedBall 0 (1/2)`. -/
lemma cauchyBS_L1_bound {g : ℂ → ℂ} (hg : ContDiff ℝ smTop g) (hcs : HasCompactSupport g)
    (hsupp : tsupport g ⊆ Metric.closedBall (0 : ℂ) (1 / 2)) :
    ∫ z in Metric.ball (0 : ℂ) (1 / 2), ‖cauchyBS g z‖ ≤ 4 * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), ‖g y‖ := by
  let gr : ℂ → ℝ := fun w => (g w).re
  let gi : ℂ → ℝ := fun w => (g w).im
  have hpt : ∀ z : ℂ, ‖cauchyBS g z‖ ≤
      (1 / Real.pi) * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹ := fun z => by
    have hbd1 : ∀ (f : ℂ → ℝ), Continuous f → (∀ y, y ∉ Metric.closedBall (0 : ℂ) (1 / 2) → f y = 0) →
        ∀ (k : ℂ → ℝ), Measurable k → (∀ u, |k u| ≤ (‖u‖)⁻¹) →
        |∫ u : ℂ, f (z - u) * k u| ≤ ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |f y| * (‖z - y‖)⁻¹ := by
      intro f hf hf0 k hk hkb
      have hsh : ∫ u : ℂ, f (z - u) * k u = ∫ y : ℂ, f y * k (z - y) := by
        have h1 := MeasureTheory.integral_sub_left_eq_self (μ := volume) (fun y : ℂ => f y * k (z - y)) z
        simpa only [sub_sub_cancel] using h1
      rw [hsh, (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hf0 y hy, zero_mul]).symm]
      calc |∫ y in Metric.closedBall (0 : ℂ) (1 / 2), f y * k (z - y)|
          ≤ ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |f y * k (z - y)| := by
            rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Real.norm_eq_abs])
        _ ≤ ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |f y| * (‖z - y‖)⁻¹ := by
            obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hf.continuousOn
            have hdom : IntegrableOn (fun y => max Mf 0 * (‖z - y‖)⁻¹) (Metric.closedBall (0 : ℂ) (1 / 2)) := by
              have hinv : IntegrableOn (fun y => (‖y - z‖)⁻¹) (Metric.closedBall z 1) :=
                integrableOn_inv_norm_ball z zero_le_one
              by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 2)
              · exact (IntegrableOn.mono_set (hinv.const_mul (max Mf 0)) (fun y hy => by
                  simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz hy ⊢
                  calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
                    _ ≤ 1 / 2 + 1 / 2 := add_le_add hy hz
                    _ = 1 := by norm_num))
                  |>.congr_fun (fun y _ => by rw [norm_sub_rev]) measurableSet_closedBall
              · have hinv2 : IntegrableOn (fun y => (‖y - z‖)⁻¹) (Metric.closedBall z (‖z‖ + 1)) :=
                  integrableOn_inv_norm_ball z (by positivity)
                exact (IntegrableOn.mono_set (hinv2.const_mul (max Mf 0)) (fun y hy => by
                  simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hy ⊢
                  calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
                    _ ≤ 1 / 2 + ‖z‖ := add_le_add hy le_rfl
                    _ ≤ ‖z‖ + 1 := by linarith only))
                  |>.congr_fun (fun y _ => by rw [norm_sub_rev]) measurableSet_closedBall
            have hfl : IntegrableOn (fun y => |f y| * (‖z - y‖)⁻¹) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
              hdom.mono' (hf.measurable.abs.mul ((measurable_const.sub measurable_id).norm.inv)).aestronglyMeasurable
                ((ae_restrict_mem measurableSet_closedBall).mono fun y hy => by
                  rw [Real.norm_of_nonneg (by positivity)]
                  have h0 := hMf y hy; rw [Real.norm_eq_abs] at h0
                  exact mul_le_mul_of_nonneg_right (h0.trans (le_max_left _ _)) (by positivity))
            have hfkl : IntegrableOn (fun y => |f y * k (z - y)|) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
              hfl.mono' (hf.measurable.mul (hk.comp (measurable_const.sub measurable_id))).abs.aestronglyMeasurable
                (Filter.Eventually.of_forall fun y => by
                  rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
                  exact mul_le_mul_of_nonneg_left (hkb _) (abs_nonneg _))
            exact setIntegral_mono_on hfkl hfl measurableSet_closedBall fun y _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hkb _) (abs_nonneg _)
    have hgr0 : ∀ y, y ∉ Metric.closedBall (0 : ℂ) (1 / 2) → gr y = 0 := fun y hy => by
      have : g y = 0 := by by_contra hn; exact hy (hsupp (subset_tsupport g hn))
      simp [gr, this]
    have hgi0 : ∀ y, y ∉ Metric.closedBall (0 : ℂ) (1 / 2) → gi y = 0 := fun y hy => by
      have : g y = 0 := by by_contra hn; exact hy (hsupp (subset_tsupport g hn))
      simp [gi, this]
    have hkre : ∀ u : ℂ, |u.re / ‖u‖ ^ 2| ≤ (‖u‖)⁻¹ := fun u => by
      by_cases h0 : u = 0; · simp [h0]
      · have hp : 0 < ‖u‖ := norm_pos_iff.mpr h0
        rw [abs_div, abs_of_pos (pow_pos hp 2)]
        exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm u) (by positivity)).trans_eq (by field_simp [hp.ne'])
    have hkim : ∀ u : ℂ, |u.im / ‖u‖ ^ 2| ≤ (‖u‖)⁻¹ := fun u => by
      by_cases h0 : u = 0; · simp [h0]
      · have hp : 0 < ‖u‖ := norm_pos_iff.mpr h0
        rw [abs_div, abs_of_pos (pow_pos hp 2)]
        exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm u) (by positivity)).trans_eq (by field_simp [hp.ne'])
    have h1 := hbd1 gr (Complex.continuous_re.comp hg.continuous) hgr0 (fun u => u.re / ‖u‖ ^ 2)
      (Complex.continuous_re.measurable.div (measurable_norm.pow_const 2)) hkre
    have h2 := hbd1 gi (Complex.continuous_im.comp hg.continuous) hgi0 (fun u => u.im / ‖u‖ ^ 2)
      (Complex.continuous_im.measurable.div (measurable_norm.pow_const 2)) hkim
    have h3 := hbd1 gi (Complex.continuous_im.comp hg.continuous) hgi0 (fun u => u.re / ‖u‖ ^ 2)
      (Complex.continuous_re.measurable.div (measurable_norm.pow_const 2)) hkre
    have h4 := hbd1 gr (Complex.continuous_re.comp hg.continuous) hgr0 (fun u => u.im / ‖u‖ ^ 2)
      (Complex.continuous_im.measurable.div (measurable_norm.pow_const 2)) hkim
    have hnorm_le : ‖cauchyBS g z‖ ≤ |bsA2 gr z - bsA1 gi z| + |bsA2 gi z + bsA1 gr z| := by
      dsimp [cauchyBS]
      calc _ ≤ ‖((bsA2 gr z - bsA1 gi z : ℝ) : ℂ)‖ + ‖Complex.I * ((bsA2 gi z + bsA1 gr z : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |bsA2 gr z - bsA1 gi z| + |bsA2 gi z + bsA1 gr z| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hs1 : |bsA2 gr z - bsA1 gi z| ≤ (1 / (2 * Real.pi)) * ((∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |gr y| * (‖z - y‖)⁻¹) +
        ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |gi y| * (‖z - y‖)⁻¹) := by
      dsimp [bsA2, bsA1]
      rw [show (1 / (2 * Real.pi)) * (∫ u, gr (z - u) * (u.re / ‖u‖ ^ 2)) -
            -(1 / (2 * Real.pi)) * (∫ u, gi (z - u) * (u.im / ‖u‖ ^ 2)) =
            (1 / (2 * Real.pi)) * ((∫ u, gr (z - u) * (u.re / ‖u‖ ^ 2)) + (∫ u, gi (z - u) * (u.im / ‖u‖ ^ 2))) by ring,
          abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
    have hs2 : |bsA2 gi z + bsA1 gr z| ≤ (1 / (2 * Real.pi)) * ((∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |gi y| * (‖z - y‖)⁻¹) +
        ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |gr y| * (‖z - y‖)⁻¹) := by
      dsimp [bsA2, bsA1]
      rw [show (1 / (2 * Real.pi)) * (∫ u, gi (z - u) * (u.re / ‖u‖ ^ 2)) +
            -(1 / (2 * Real.pi)) * (∫ u, gr (z - u) * (u.im / ‖u‖ ^ 2)) =
            (1 / (2 * Real.pi)) * ((∫ u, gi (z - u) * (u.re / ‖u‖ ^ 2)) - (∫ u, gr (z - u) * (u.im / ‖u‖ ^ 2))) by ring,
          abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h3 h4)) (by positivity)
    have hi_f : ∀ (f : ℂ → ℝ), Continuous f → IntegrableOn (fun y => |f y| * (‖z - y‖)⁻¹) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
      fun f hf => by
        obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hf.continuousOn
        have hinv : IntegrableOn (fun y => (‖y - z‖)⁻¹) (Metric.closedBall z (‖z‖ + 1)) := integrableOn_inv_norm_ball z (by positivity)
        have hdom : IntegrableOn (fun y => max Mf 0 * (‖z - y‖)⁻¹) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
          (IntegrableOn.mono_set (hinv.const_mul (max Mf 0)) (fun y hy => by
            simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hy ⊢
            calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
              _ ≤ 1 / 2 + ‖z‖ := add_le_add hy le_rfl
              _ ≤ ‖z‖ + 1 := by linarith only))
            |>.congr_fun (fun y _ => by rw [norm_sub_rev]) measurableSet_closedBall
        exact hdom.mono' (hf.measurable.abs.mul ((measurable_const.sub measurable_id).norm.inv)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_closedBall).mono fun y hy => by
            rw [Real.norm_of_nonneg (by positivity)]
            have h0 := hMf y hy; rw [Real.norm_eq_abs] at h0
            exact mul_le_mul_of_nonneg_right (h0.trans (le_max_left _ _)) (by positivity))
    have hsum_i := integral_add (hi_f gr (Complex.continuous_re.comp hg.continuous)) (hi_f gi (Complex.continuous_im.comp hg.continuous))
    have hmul_eq : (fun y => |gr y| * (‖z - y‖)⁻¹ + |gi y| * (‖z - y‖)⁻¹) = fun y => (|gr y| + |gi y|) * (‖z - y‖)⁻¹ :=
      funext fun y => by ring
    change ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (|gr y| * (‖z - y‖)⁻¹ + |gi y| * (‖z - y‖)⁻¹) = _ at hsum_i
    rw [hmul_eq] at hsum_i
    have h2pi : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
    have hcomb := add_le_add hs1 hs2
    rw [← mul_add] at hcomb
    have hsum_nn : 0 ≤ ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹ :=
      setIntegral_nonneg measurableSet_closedBall fun _ _ => mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))
    calc ‖cauchyBS g z‖ ≤ |bsA2 gr z - bsA1 gi z| + |bsA2 gi z + bsA1 gr z| := hnorm_le
      _ ≤ (1 / (2 * Real.pi)) * (2 * ((∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |gr y| * (‖z - y‖)⁻¹) +
            (∫ y in Metric.closedBall (0 : ℂ) (1 / 2), |gi y| * (‖z - y‖)⁻¹))) := by linarith only [hcomb]
      _ = (1 / Real.pi) * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹ := by
          rw [hsum_i]; ring
  have hdom_bd : ∫ z in Metric.ball (0 : ℂ) (1 / 2),
      ((1 / Real.pi) * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹) ≤
      4 * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), ‖g y‖ := by
    have hlin : ∫ z in Metric.ball (0 : ℂ) (1 / 2),
        (∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹) =
        ∫ y in Metric.closedBall (0 : ℂ) (1 / 2),
          (∫ z in Metric.ball (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹) := by
      have hprod_i : Integrable (fun p : ℂ × ℂ => (|gr p.2| + |gi p.2|) * (‖p.1 - p.2‖)⁻¹)
          ((volume.restrict (Metric.ball (0 : ℂ) (1 / 2))).prod (volume.restrict (Metric.closedBall (0 : ℂ) (1 / 2)))) := by
        obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hg.continuous.continuousOn
        have hM_nn : 0 ≤ max Mg 0 := le_max_right _ _
        have hfin : ∫⁻ p : ℂ × ℂ, ‖(|gr p.2| + |gi p.2|) * (‖p.1 - p.2‖)⁻¹‖ₑ
            ∂((volume.restrict (Metric.ball (0 : ℂ) (1 / 2))).prod (volume.restrict (Metric.closedBall (0 : ℂ) (1 / 2)))) < ⊤ := by
          rw [lintegral_prod_symm]
          · have hinner_le : ∀ y ∈ Metric.closedBall (0 : ℂ) (1 / 2),
                ∫⁻ z in Metric.ball (0 : ℂ) (1 / 2), ‖(|gr y| + |gi y|) * (‖z - y‖)⁻¹‖ₑ ≤
                ENNReal.ofReal (2 * max Mg 0 * (2 * Real.pi * 1)) := fun y hy => by
              have hgb : |gr y| + |gi y| ≤ 2 * max Mg 0 := by
                have h0 := hMg y hy
                have h1 : |(g y).re| ≤ max Mg 0 := (Complex.abs_re_le_norm (g y)).trans (h0.trans (le_max_left Mg 0))
                have h2 : |(g y).im| ≤ max Mg 0 := (Complex.abs_im_le_norm (g y)).trans (h0.trans (le_max_left Mg 0))
                change |(g y).re| + |(g y).im| ≤ 2 * max Mg 0; linarith only [h1, h2]
              have hsub_y : Metric.ball (0 : ℂ) (1 / 2) ⊆ Metric.closedBall y 1 := fun z hz => by
                simp only [Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz hy ⊢
                linarith only [norm_sub_le z y, hz, hy]
              have hi_y := integral_inv_norm_ball y zero_le_one
              have hin_y : IntegrableOn (fun z : ℂ => (‖z - y‖)⁻¹) (Metric.closedBall y 1) :=
                integrableOn_inv_norm_ball y zero_le_one
              calc ∫⁻ z in Metric.ball (0 : ℂ) (1 / 2), ‖(|gr y| + |gi y|) * (‖z - y‖)⁻¹‖ₑ
                  ≤ ∫⁻ z in Metric.ball (0 : ℂ) (1 / 2), ENNReal.ofReal (2 * max Mg 0 * (‖z - y‖)⁻¹) :=
                    setLIntegral_mono' measurableSet_ball fun z _ => by
                      rw [Real.eNorm_eq_ofReal (by positivity)]
                      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hgb (by positivity))
                _ ≤ ∫⁻ z in Metric.closedBall y 1, ENNReal.ofReal (2 * max Mg 0 * (‖z - y‖)⁻¹) :=
                    MeasureTheory.lintegral_mono_set hsub_y
                _ = ENNReal.ofReal (2 * max Mg 0 * (2 * Real.pi * 1)) := by
                    rw [← ofReal_integral_eq_lintegral_ofReal (hin_y.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity),
                        integral_const_mul, hi_y]
            calc ∫⁻ y in Metric.closedBall (0 : ℂ) (1 / 2), ∫⁻ z in Metric.ball (0 : ℂ) (1 / 2), _
                ≤ ∫⁻ _y in Metric.closedBall (0 : ℂ) (1 / 2), ENNReal.ofReal (2 * max Mg 0 * (2 * Real.pi * 1)) :=
                  setLIntegral_mono_ae measurable_const.aemeasurable
                    (Filter.Eventually.of_forall fun y hy => hinner_le y hy)
              _ < ⊤ := by
                  rw [lintegral_const, Measure.restrict_apply_univ]
                  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1 / 2))
          · exact (((Complex.continuous_re.comp hg.continuous).comp continuous_snd).measurable.abs.add
              ((Complex.continuous_im.comp hg.continuous).comp continuous_snd).measurable.abs |>.mul
              ((measurable_fst.sub measurable_snd).norm.inv)).eNorm.aemeasurable
        exact ⟨(((Complex.continuous_re.comp hg.continuous).comp continuous_snd).measurable.abs.add
          ((Complex.continuous_im.comp hg.continuous).comp continuous_snd).measurable.abs |>.mul
          ((measurable_fst.sub measurable_snd).norm.inv)).aestronglyMeasurable, hfin⟩
      exact MeasureTheory.integral_integral_swap hprod_i
    rw [integral_const_mul, hlin]
    have hpt_y : ∀ y ∈ Metric.closedBall (0 : ℂ) (1 / 2),
        ∫ z in Metric.ball (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹ ≤ 2 * Real.pi * (2 * ‖g y‖) := fun y hy => by
      rw [integral_const_mul]
      have hsub_y : Metric.ball (0 : ℂ) (1 / 2) ⊆ Metric.closedBall y 1 := fun z hz => by
        simp only [Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz hy ⊢
        linarith only [norm_sub_le z y, hz, hy]
      have hi1 : ∫ z in Metric.ball (0 : ℂ) (1 / 2), (‖z - y‖)⁻¹ ≤ 2 * Real.pi * 1 := by
        calc _ ≤ ∫ z in Metric.closedBall y 1, (‖z - y‖)⁻¹ :=
              setIntegral_mono_set (integrableOn_inv_norm_ball y zero_le_one)
                (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hsub_y)
          _ = 2 * Real.pi * 1 := integral_inv_norm_ball y zero_le_one
      have hgn : |gr y| + |gi y| ≤ 2 * ‖g y‖ := by
        linarith only [Complex.abs_re_le_norm (g y), Complex.abs_im_le_norm (g y)]
      calc (|gr y| + |gi y|) * ∫ z in Metric.ball (0 : ℂ) (1 / 2), (‖z - y‖)⁻¹
          ≤ (2 * ‖g y‖) * (2 * Real.pi * 1) := mul_le_mul hgn hi1 (setIntegral_nonneg measurableSet_ball fun _ _ => by positivity) (by positivity)
        _ = 2 * Real.pi * (2 * ‖g y‖) := by ring
    have hI_l : IntegrableOn (fun y => ∫ z in Metric.ball (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹)
        (Metric.closedBall (0 : ℂ) (1 / 2)) := by
      have hI_r : IntegrableOn (fun y => 2 * Real.pi * (2 * ‖g y‖)) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
        (hg.continuous.norm.const_mul 2 |>.const_mul (2 * Real.pi)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))
      refine hI_r.mono' ?_ ((ae_restrict_mem measurableSet_closedBall).mono fun y hy => by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => by positivity)]
        exact hpt_y y hy)
      exact (StronglyMeasurable.integral_prod_left (f := fun z y => (|gr y| + |gi y|) * (‖z - y‖)⁻¹)
        (((Complex.continuous_re.comp hg.continuous).comp continuous_snd).measurable.abs.add
         ((Complex.continuous_im.comp hg.continuous).comp continuous_snd).measurable.abs |>.mul
         ((measurable_fst.sub measurable_snd).norm.inv)).stronglyMeasurable).aestronglyMeasurable
    have hI_r : IntegrableOn (fun y => 2 * Real.pi * (2 * ‖g y‖)) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
      (hg.continuous.norm.const_mul 2 |>.const_mul (2 * Real.pi)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))
    have hm := setIntegral_mono_on hI_l hI_r measurableSet_closedBall hpt_y
    rw [integral_const_mul, integral_const_mul] at hm
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc (1 / Real.pi) * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2),
          (∫ z in Metric.ball (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹)
        ≤ (1 / Real.pi) * (2 * Real.pi * (2 * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), ‖g y‖)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 4 * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), ‖g y‖ := by field_simp [hpi]; ring
  have hI_W : IntegrableOn (fun z => ‖cauchyBS g z‖) (Metric.ball (0 : ℂ) (1 / 2)) :=
    (contDiff_cauchyBS hg hcs).continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))
      |>.mono_set Metric.ball_subset_closedBall
  have hI_rhs : IntegrableOn (fun z => (1 / Real.pi) * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹)
      (Metric.ball (0 : ℂ) (1 / 2)) := by
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hg.continuous.continuousOn
    refine (integrableOn_const (C := 4 * max Mg 0) (measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1 / 2)).ne).mono' ?_
      ((ae_restrict_mem measurableSet_ball).mono fun z hz => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_closedBall fun _ _ => by positivity))]
        have hsub_z : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.closedBall z 1 := fun y hy => by
          simp only [Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz hy ⊢
          linarith only [norm_sub_le y z, hz, hy]
        have hdom_z : IntegrableOn (fun y : ℂ => 2 * max Mg 0 * (‖z - y‖)⁻¹) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
          (IntegrableOn.mono_set ((integrableOn_inv_norm_ball z zero_le_one).const_mul (2 * max Mg 0)) hsub_z).congr_fun
            (fun y _ => by dsimp only; rw [norm_sub_rev]) measurableSet_closedBall
        have hfl_z : IntegrableOn (fun y : ℂ => (|gr y| + |gi y|) * (‖z - y‖)⁻¹) (Metric.closedBall (0 : ℂ) (1 / 2)) :=
          hdom_z.mono'
            (((Complex.continuous_re.comp hg.continuous).measurable.abs.add (Complex.continuous_im.comp hg.continuous).measurable.abs).mul
              ((measurable_const.sub measurable_id).norm.inv)).aestronglyMeasurable
            ((ae_restrict_mem measurableSet_closedBall).mono fun y hy => by
              rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))]
              have h0 := hMg y hy
              have h1 : |(g y).re| ≤ max Mg 0 := (Complex.abs_re_le_norm (g y)).trans (h0.trans (le_max_left Mg 0))
              have h2 : |(g y).im| ≤ max Mg 0 := (Complex.abs_im_le_norm (g y)).trans (h0.trans (le_max_left Mg 0))
              exact mul_le_mul_of_nonneg_right (by change |(g y).re| + |(g y).im| ≤ 2 * max Mg 0; linarith only [h1, h2]) (inv_nonneg.mpr (norm_nonneg _)))
        have hm := setIntegral_mono_on hfl_z hdom_z measurableSet_closedBall fun y hy => by
          have h0 := hMg y hy
          have h1 : |(g y).re| ≤ max Mg 0 := (Complex.abs_re_le_norm (g y)).trans (h0.trans (le_max_left Mg 0))
          have h2 : |(g y).im| ≤ max Mg 0 := (Complex.abs_im_le_norm (g y)).trans (h0.trans (le_max_left Mg 0))
          exact mul_le_mul_of_nonneg_right (by change |(g y).re| + |(g y).im| ≤ 2 * max Mg 0; linarith only [h1, h2]) (inv_nonneg.mpr (norm_nonneg _))
        have hle_z : ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (|gr y| + |gi y|) * (‖z - y‖)⁻¹ ≤
            2 * max Mg 0 * (2 * Real.pi * 1) := hm.trans (by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), (‖z - y‖)⁻¹
              ≤ ∫ y in Metric.closedBall z 1, (‖y - z‖)⁻¹ := by
                rw [setIntegral_congr_fun measurableSet_closedBall fun y _ => by rw [norm_sub_rev]]
                exact setIntegral_mono_set (integrableOn_inv_norm_ball z zero_le_one)
                  (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hsub_z)
            _ = 2 * Real.pi * 1 := integral_inv_norm_ball z zero_le_one)
        calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * (2 * max Mg 0 * (2 * Real.pi * 1)) :=
              mul_le_mul_of_nonneg_left hle_z (by positivity)
          _ = 4 * max Mg 0 := by field_simp [Real.pi_ne_zero]; ring)
    exact (stronglyMeasurable_const.mul (StronglyMeasurable.integral_prod_right
      (f := fun z y => (|gr y| + |gi y|) * (‖z - y‖)⁻¹)
      (((Complex.continuous_re.comp hg.continuous).comp continuous_snd).measurable.abs.add
       ((Complex.continuous_im.comp hg.continuous).comp continuous_snd).measurable.abs |>.mul
       ((measurable_fst.sub measurable_snd).norm.inv)).stronglyMeasurable)).aestronglyMeasurable
  exact (setIntegral_mono_on hI_W hI_rhs measurableSet_ball fun z _ => hpt z).trans hdom_bd

/-- 2D disc mean-value inequality for any smooth complex function satisfying Cauchy-Riemann (`∂̄ h = 0`)
    on `ball 0 R`: if `closedBall z ρ ⊆ ball 0 R` (`ρ > 0`), then `‖h z‖ ≤ (1 / (π ρ²)) ∫_{ball z ρ} ‖h w‖ dw`. -/
lemma holom_disc_mvp {R : ℝ} {h : ℂ → ℂ} (hh : ContDiff ℝ smTop h)
    (hcr : ∀ w ∈ Metric.ball (0 : ℂ) R,
      deriv (fun t : ℝ => h (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => h (w + Complex.I * (t : ℂ))) 0 = 0)
    {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hsub : Metric.closedBall z ρ ⊆ Metric.ball (0 : ℂ) R) :
    ‖h z‖ ≤ (1 / (Real.pi * ρ ^ 2)) * ∫ w in Metric.ball z ρ, ‖h w‖ := by
  have hdiff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) R) := by
    intro w hw
    refine (DifferentiableAt.differentiableWithinAt ?_)
    have hfd := (hh.differentiable smTop_ne_zero w).hasFDerivAt
    have hr_cd : ContDiff ℝ smTop (fun q => (h q).re) := Complex.reCLM.contDiff.comp hh
    have hi_cd : ContDiff ℝ smTop (fun q => (h q).im) := Complex.imCLM.contDiff.comp hh
    have hux : fderiv ℝ h w 1 = deriv (fun t : ℝ => h (w + (t : ℂ))) 0 := by
      have hr1 := (hasDerivAt_x_comp (hr_cd.differentiable smTop_ne_zero w))
      have hi1 := (hasDerivAt_x_comp (hi_cd.differentiable smTop_ne_zero w))
      have h1 : HasDerivAt (fun t : ℝ => h (w + (t : ℂ)))
          (((fderiv ℝ (fun q => (h q).re) w 1 : ℝ) : ℂ) + Complex.I * ((fderiv ℝ (fun q => (h q).im) w 1 : ℝ) : ℂ)) 0 := by
        have heq : (fun t : ℝ => h (w + (t : ℂ))) = fun t : ℝ => ((h (w + (t : ℂ))).re : ℂ) + Complex.I * ((h (w + (t : ℂ))).im : ℂ) :=
          funext fun t => by apply Complex.ext <;> simp
        rw [heq]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr1).add ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hi1).const_mul Complex.I)
      have hr2 : fderiv ℝ (fun q => (h q).re) w 1 = (fderiv ℝ h w 1).re := by
        have := (Complex.reCLM.hasFDerivAt.comp w hfd).fderiv; exact congrArg (fun L => L 1) this
      have hi2 : fderiv ℝ (fun q => (h q).im) w 1 = (fderiv ℝ h w 1).im := by
        have := (Complex.imCLM.hasFDerivAt.comp w hfd).fderiv; exact congrArg (fun L => L 1) this
      rw [h1.deriv, hr2, hi2]; apply Complex.ext <;> simp
    have huy : fderiv ℝ h w Complex.I = deriv (fun t : ℝ => h (w + Complex.I * (t : ℂ))) 0 := by
      have hr1 := (hasDerivAt_y_comp (hr_cd.differentiable smTop_ne_zero w))
      have hi1 := (hasDerivAt_y_comp (hi_cd.differentiable smTop_ne_zero w))
      have h1 : HasDerivAt (fun t : ℝ => h (w + Complex.I * (t : ℂ)))
          (((fderiv ℝ (fun q => (h q).re) w Complex.I : ℝ) : ℂ) + Complex.I * ((fderiv ℝ (fun q => (h q).im) w Complex.I : ℝ) : ℂ)) 0 := by
        have heq : (fun t : ℝ => h (w + Complex.I * (t : ℂ))) = fun t : ℝ => ((h (w + Complex.I * (t : ℂ))).re : ℂ) + Complex.I * ((h (w + Complex.I * (t : ℂ))).im : ℂ) :=
          funext fun t => by apply Complex.ext <;> simp
        rw [heq]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr1).add ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hi1).const_mul Complex.I)
      have hr2 : fderiv ℝ (fun q => (h q).re) w Complex.I = (fderiv ℝ h w Complex.I).re := by
        have := (Complex.reCLM.hasFDerivAt.comp w hfd).fderiv; exact congrArg (fun L => L Complex.I) this
      have hi2 : fderiv ℝ (fun q => (h q).im) w Complex.I = (fderiv ℝ h w Complex.I).im := by
        have := (Complex.imCLM.hasFDerivAt.comp w hfd).fderiv; exact congrArg (fun L => L Complex.I) this
      rw [h1.deriv, hr2, hi2]; apply Complex.ext <;> simp
    have hI_eq : fderiv ℝ h w Complex.I = Complex.I * fderiv ℝ h w 1 := by
      have h0 := hcr w hw
      rw [← hux, ← huy] at h0
      have := congrArg (fun c => -Complex.I * c) h0
      simp only [mul_add, mul_zero, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at this
      linear_combination this
    have hlin_c : ∀ v : ℂ, fderiv ℝ h w v = v * fderiv ℝ h w 1 := fun v => by
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
      conv_lhs => rw [hv, map_add, map_smul, map_smul, hI_eq]
      rw [Complex.real_smul, Complex.real_smul]
      conv_rhs => rw [hv, Complex.real_smul, Complex.real_smul]
      ring
    have hfd_c : HasFDerivAt h (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (fderiv ℝ h w 1)) w := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp hfd
      refine ho.congr_left fun v => ?_
      simp [hlin_c v, smul_eq_mul]
    exact (hasDerivAt_iff_hasFDerivAt.mpr hfd_c).differentiableAt
  have hcirc : ∀ s ∈ Set.Ioc (0 : ℝ) ρ,
      ‖h z‖ ≤ (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖h (z + (s : ℂ) * Complex.exp (Complex.I * θ))‖ := by
    intro s hs
    have hsc : DiffContOnCl ℂ h (Metric.ball z s) :=
      (hdiff.mono (fun w hw => hsub (Metric.closedBall_subset_closedBall hs.2 (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hw)))).diffContOnCl_ball
        (closure_ball z hs.1.ne').symm.subset
    have hci := hsc.circleIntegral_sub_inv_smul (Metric.mem_ball_self hs.1)
    have havg : (1 / (2 * Real.pi * Complex.I)) * (∮ w in C(z, s), (w - z)⁻¹ • h w) = h z := by
      rw [hci, smul_eq_mul]
      have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp [hne]
    have hparam : (1 / (2 * Real.pi * Complex.I)) * (∮ w in C(z, s), (w - z)⁻¹ • h w) =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi, h (circleMap z s θ) := by
      rw [circleIntegral]
      calc (1 / (2 * Real.pi * Complex.I)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
            deriv (circleMap z s) θ • (circleMap z s θ - z)⁻¹ • h (circleMap z s θ)
          = (1 / (2 * Real.pi * Complex.I)) * ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.I * h (circleMap z s θ) := by
            congr 1; exact intervalIntegral.integral_congr fun θ _ => by
              rw [deriv_circleMap, circleMap_sub_center, smul_eq_mul, smul_eq_mul, ← mul_assoc]
              have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
              have hne : (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
                mul_ne_zero hsne (Complex.exp_ne_zero _)
              have hcm : circleMap 0 s θ = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by simp [circleMap]
              rw [hcm, show (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
                  ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = Complex.I by field_simp [hne, hsne]]
        _ = (1 / (2 * Real.pi * Complex.I)) * (Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, h (circleMap z s θ)) := by
            rw [intervalIntegral.integral_const_mul]
        _ = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi, h (circleMap z s θ) := by
            field_simp [Complex.I_ne_zero, (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    have hnorm_eq : ‖h z‖ ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖h (circleMap z s θ)‖ := by
      rw [← havg, hparam, norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
        rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_of_nonneg (by positivity), one_div]]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm (by positivity)) (by positivity)
    have hshift : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖h (circleMap z s θ)‖ =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖h (z + (s : ℂ) * Complex.exp (Complex.I * θ))‖ := by
      have hper : Function.Periodic (fun θ : ℝ => ‖h (circleMap z s θ)‖) (2 * Real.pi) := fun θ => by
        simp only [circleMap, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      simp only [zero_add] at h1
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
      rw [← h1, intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      simp [circleMap, mul_comm Complex.I]
    rwa [hshift] at hnorm_eq
  -- Integrate `s * ‖h z‖ ≤ (1/(2π)) ∫_{Ioo (-π) π} s * ‖h(z + s e^{iθ})‖ dθ` over `s ∈ Ioc 0 ρ`!
  have hsh : ∫ w in Metric.ball z ρ, ‖h w‖ = ∫ w in Metric.ball (0 : ℂ) ρ, ‖h (z + w)‖ := by
    have hm : MeasurePreserving (fun w : ℂ => z + w) volume volume := measurePreserving_add_left volume z
    have hpre : (fun w : ℂ => z + w) ⁻¹' Metric.ball z ρ = Metric.ball (0 : ℂ) ρ := by
      ext w; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre, ← hm.setIntegral_preimage_emb (measurableEmbedding_addLeft z) (fun w => ‖h w‖) (Metric.ball z ρ)]
  rw [hsh]
  have hpol : ∫ w in Metric.ball (0 : ℂ) ρ, ‖h (z + w)‖ =
      ∫ s in Set.Ioo (0 : ℝ) ρ, ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖h (z + (s : ℂ) * Complex.exp (Complex.I * θ))‖ := by
    have hsym := (Complex.integral_comp_polarCoord_symm (fun w : ℂ => (Metric.ball (0 : ℂ) ρ).indicator (fun w => ‖h (z + w)‖) w)).symm
    rw [integral_indicator measurableSet_ball] at hsym
    have hIc : IntegrableOn (fun w : ℂ => ‖h (z + w)‖) (Metric.ball (0 : ℂ) ρ) :=
      ((hh.continuous.comp (continuous_const.add continuous_id)).norm.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ρ)).mono_set Metric.ball_subset_closedBall
    have hI : Integrable (fun w : ℂ => (Metric.ball (0 : ℂ) ρ).indicator (fun w => ‖h (z + w)‖) w) :=
      (integrable_indicator_iff measurableSet_ball).mpr hIc
    have hIp : IntegrableOn (fun p : ℝ × ℝ => p.1 • (Metric.ball (0 : ℂ) ρ).indicator (fun w => ‖h (z + w)‖) (Complex.polarCoord.symm p))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      obtain ⟨Mh, hMh⟩ := (isCompact_closedBall z ρ).exists_bound_of_continuousOn hh.continuous.continuousOn
      have hdom2 : IntegrableOn (fun p : ℝ × ℝ => (Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => ρ * max Mh 0) p)
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
        ((integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
          (integrableOn_const (by rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))).integrableOn
      refine hdom2.mono' ?_ ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)).mono fun p hp => ?_)
      · have hsym_m : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
          have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
              fun p : ℝ × ℝ => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
            funext fun p => by rw [Complex.polarCoord_symm_apply]
          rw [heq]; fun_prop
        exact (measurable_fst.smul (((hh.continuous.comp (continuous_const.add continuous_id)).norm.measurable.indicator measurableSet_ball).comp
          hsym_m)).aestronglyMeasurable
      · by_cases hsl : p.1 < ρ
        · have hp1 : 0 < p.1 := hp.1
          rw [Set.indicator_of_mem (show p ∈ Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi from ⟨⟨hp1, hsl⟩, hp.2⟩)]
          have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) ρ := by
            simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hp1, hsl]
          have hmc : z + Complex.polarCoord.symm p ∈ Metric.closedBall z ρ := by
            simpa [Metric.mem_closedBall, dist_eq_norm, Metric.mem_ball] using (Metric.ball_subset_closedBall hmem)
          rw [Set.indicator_of_mem hmem, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hp1.le (norm_nonneg _))]
          exact mul_le_mul hsl.le ((hMh _ hmc).trans (le_max_left _ _)) (norm_nonneg _) hρ.le
        · have hp1 : 0 < p.1 := hp.1
          have hnmem : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) ρ := by
            simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hp1]
            exact not_lt.mp hsl
          rw [Set.indicator_of_notMem hnmem, smul_zero, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => mul_nonneg hρ.le (le_max_right _ _)) p
    rw [hsym, show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
        Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hIp]
    have heq_I : ∀ s ∈ Set.Ioi (0 : ℝ),
        (∫ y in Set.Ioo (-Real.pi) Real.pi,
          (s, y).1 • (Metric.ball (0 : ℂ) ρ).indicator (fun w => ‖h (z + w)‖) (Complex.polarCoord.symm (s, y))) =
        (Set.Ioo (0 : ℝ) ρ).indicator (fun s => ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖h (z + (s : ℂ) * Complex.exp (Complex.I * θ))‖) s :=
      fun s hs => by
        have hs0 : 0 < s := hs
        by_cases hsl : s < ρ
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) ρ from ⟨hs0, hsl⟩)]
          refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
          have hmem : Complex.polarCoord.symm (s, θ) ∈ Metric.ball (0 : ℂ) ρ := by
            simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hs0, hsl]
          rw [Set.indicator_of_mem hmem, Complex.polarCoord_symm_apply]
          simp [mul_comm Complex.I, smul_eq_mul, Complex.exp_mul_I]
        · rw [Set.indicator_of_notMem (fun (hm : s ∈ Set.Ioo (0 : ℝ) ρ) => hsl hm.2)]
          refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ => ?_
          have hnmem : Complex.polarCoord.symm (s, θ) ∉ Metric.ball (0 : ℂ) ρ := by
            simp only [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hs0]
            exact hsl
          rw [Set.indicator_of_notMem hnmem, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi heq_I,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right Set.Ioo_subset_Ioi_self]
  rw [hpol]
  have hI_s : IntegrableOn (fun s : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖h (z + (s : ℂ) * Complex.exp (Complex.I * θ))‖)
      (Set.Ioo (0 : ℝ) ρ) := by
    obtain ⟨Mh, hMh⟩ := (isCompact_closedBall z ρ).exists_bound_of_continuousOn hh.continuous.continuousOn
    refine (integrableOn_const (C := 2 * Real.pi * ρ * max Mh 0)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ => mul_nonneg hs.1.le (norm_nonneg _))]
        calc _ ≤ ∫ _θ in Set.Ioo (-Real.pi) Real.pi, ρ * max Mh 0 :=
              setIntegral_mono_on
                (((continuous_const.mul (hh.continuous.comp (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))).norm).continuousOn.integrableOn_compact
                  (isCompact_Icc (a := -Real.pi) (b := Real.pi))).mono_set Set.Ioo_subset_Icc_self)
                (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
                measurableSet_Ioo fun θ _ => by
                  have hm : z + (s : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.closedBall z ρ := by
                    simp [Metric.mem_closedBall, dist_eq_norm, Complex.norm_exp_I_mul_ofReal, abs_of_pos hs.1, hs.2.le]
                  exact mul_le_mul hs.2.le ((hMh _ hm).trans (le_max_left _ _)) (norm_nonneg (h _)) hρ.le
          _ = 2 * Real.pi * ρ * max Mh 0 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]
              ring)
    have hcm : Continuous (Function.uncurry fun s θ : ℝ => s * ‖h (z + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :=
      continuous_fst.mul (hh.continuous.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))).norm
    exact (StronglyMeasurable.integral_prod_right (f := fun s θ : ℝ => s * ‖h (z + (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
      hcm.stronglyMeasurable).aestronglyMeasurable
  have hmono : ∫ s in Set.Ioo (0 : ℝ) ρ, 2 * Real.pi * s * ‖h z‖ ≤
      ∫ s in Set.Ioo (0 : ℝ) ρ, ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖h (z + (s : ℂ) * Complex.exp (Complex.I * θ))‖ := by
    refine setIntegral_mono_on
      (((continuous_const.mul continuous_id).mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := ρ)) |>.mono_set Set.Ioo_subset_Icc_self)
      hI_s measurableSet_Ioo fun s hs => ?_
    have hc := hcirc s ⟨hs.1, hs.2.le⟩
    rw [integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hs.1.le)
    calc 2 * Real.pi * s * ‖h z‖
        ≤ 2 * Real.pi * s * ((1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖h (z + (s : ℂ) * Complex.exp (Complex.I * θ))‖) := h1
      _ = s * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖h (z + (s : ℂ) * Complex.exp (Complex.I * θ))‖ := by
          field_simp [Real.pi_ne_zero]
  have hlhs_v : ∫ s in Set.Ioo (0 : ℝ) ρ, 2 * Real.pi * s * ‖h z‖ = Real.pi * ρ ^ 2 * ‖h z‖ := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le]
    have heq : (fun s : ℝ => 2 * Real.pi * s * ‖h z‖) = fun s => (2 * Real.pi * ‖h z‖) * s := funext fun s => by ring
    rw [heq, intervalIntegral.integral_const_mul, integral_id]; ring
  rw [hlhs_v] at hmono
  have hden : 0 < Real.pi * ρ ^ 2 := by positivity
  calc ‖h z‖ = (1 / (Real.pi * ρ ^ 2)) * (Real.pi * ρ ^ 2 * ‖h z‖) := by field_simp [hden.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)

/-- For holomorphic nonvanishing `A` on `ball 0 R`, `log ‖A‖` is harmonic: `Δ (log ‖A‖) = 0`. -/
lemma harmonic_log_norm_of_dbar_zero {R : ℝ} {A : ℂ → ℂ} (hA : ContDiff ℝ smTop A)
    (hne : ∀ w ∈ Metric.ball (0 : ℂ) R, A w ≠ 0)
    (hcr : ∀ w ∈ Metric.ball (0 : ℂ) R,
      deriv (fun t : ℝ => A (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => A (w + Complex.I * (t : ℂ))) 0 = 0) :
    ∀ w ∈ Metric.ball (0 : ℂ) R,
      dx (dx (fun z => Real.log ‖A z‖)) w + dy (dy (fun z => Real.log ‖A z‖)) w = 0 := by
  intro w hw
  let a : ℂ → ℝ := fun z => (A z).re
  let b : ℂ → ℝ := fun z => (A z).im
  have ha : ContDiff ℝ smTop a := Complex.reCLM.contDiff.comp hA
  have hb : ContDiff ℝ smTop b := Complex.imCLM.contDiff.comp hA
  have hcr_pt : ∀ z ∈ Metric.ball (0 : ℂ) R, dx a z = dy b z ∧ dy a z = -dx b z := fun z hz => by
    have hx : deriv (fun t : ℝ => A (z + (t : ℂ))) 0 = (dx a z : ℂ) + Complex.I * (dx b z : ℂ) := by
      have h1 : HasDerivAt (fun t : ℝ => (a (z + (t : ℂ)) : ℂ)) (dx a z : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_x_comp (ha.differentiable smTop_ne_zero z)).congr_deriv (dx_eq_fderiv (ha.differentiable smTop_ne_zero z)).symm)
      have h2 : HasDerivAt (fun t : ℝ => (b (z + (t : ℂ)) : ℂ)) (dx b z : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_x_comp (hb.differentiable smTop_ne_zero z)).congr_deriv (dx_eq_fderiv (hb.differentiable smTop_ne_zero z)).symm)
      have heq : (fun t : ℝ => A (z + (t : ℂ))) = fun t : ℝ => (a (z + (t : ℂ)) : ℂ) + Complex.I * (b (z + (t : ℂ)) : ℂ) :=
        funext fun t => by apply Complex.ext <;> simp [a, b]
      rw [heq]; exact (h1.add (h2.const_mul Complex.I)).deriv
    have hy : deriv (fun t : ℝ => A (z + Complex.I * (t : ℂ))) 0 = (dy a z : ℂ) + Complex.I * (dy b z : ℂ) := by
      have h1 : HasDerivAt (fun t : ℝ => (a (z + Complex.I * (t : ℂ)) : ℂ)) (dy a z : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_y_comp (ha.differentiable smTop_ne_zero z)).congr_deriv (dy_eq_fderiv (ha.differentiable smTop_ne_zero z)).symm)
      have h2 : HasDerivAt (fun t : ℝ => (b (z + Complex.I * (t : ℂ)) : ℂ)) (dy b z : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_y_comp (hb.differentiable smTop_ne_zero z)).congr_deriv (dy_eq_fderiv (hb.differentiable smTop_ne_zero z)).symm)
      have heq : (fun t : ℝ => A (z + Complex.I * (t : ℂ))) = fun t : ℝ => (a (z + Complex.I * (t : ℂ)) : ℂ) + Complex.I * (b (z + Complex.I * (t : ℂ)) : ℂ) :=
        funext fun t => by apply Complex.ext <;> simp [a, b]
      rw [heq]; exact (h1.add (h2.const_mul Complex.I)).deriv
    have h0 := hcr z hz; rw [hx, hy] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
    exact ⟨by linarith only [hre], by linarith only [him]⟩
  have hlap_ab : dx (dx a) w + dy (dy a) w = 0 ∧ dx (dx b) w + dy (dy b) w = 0 := by
    have hev1 : dx a =ᶠ[𝓝 w] dy b := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => (hcr_pt z hz).1
    have hev2 : dy a =ᶠ[𝓝 w] fun z => -dx b z := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => (hcr_pt z hz).2
    have hlin_x : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have hlin_y : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    have hx1 : dx (dx a) w = dx (dy b) w := Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev1 hlin_x)
    have hy1 : dy (dy a) w = dy (fun z => -dx b z) w := Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev2 hlin_y)
    have hy2 : dy (dx a) w = dy (dy b) w := Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev1 hlin_y)
    have hx2 : dx (dy a) w = dx (fun z => -dx b z) w := Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev2 hlin_x)
    have hny : dy (fun z => -dx b z) w = -dy (dx b) w := by dsimp [dy]; exact deriv.neg
    have hnx : dx (fun z => -dx b z) w = -dx (dx b) w := by dsimp [dx]; exact deriv.neg
    exact ⟨by rw [hx1, hy1, hny, dx_dy_comm hb w]; ring,
           by rw [hnx] at hx2; rw [← hy2, dx_dy_comm ha w] at *; linarith only [hx2, hy2]⟩
  -- Compute `dx (log ‖A‖) = (a a_x + b b_x) / (a² + b²)`, `dy (log ‖A‖) = (a a_y + b b_y) / (a² + b²)`,
  -- differentiate once more and cancel via CR + `hlap_ab`!
  have hlog_eq : (fun z => Real.log ‖A z‖) =ᶠ[𝓝 w] fun z => Real.log (a z ^ 2 + b z ^ 2) / 2 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => by
      dsimp only
      have hns : a z ^ 2 + b z ^ 2 = ‖A z‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, b, sq]
      rw [hns, Real.log_pow]; ring
  have hdx_l : dx (fun z => Real.log ‖A z‖) =ᶠ[𝓝 w] fun z => (a z * dx a z + b z * dx b z) / (a z ^ 2 + b z ^ 2) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => by
      have hns : a z ^ 2 + b z ^ 2 = ‖A z‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, b, sq]
      have hpos : a z ^ 2 + b z ^ 2 ≠ 0 := by rw [hns]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne z hz))
      have hev_z : (fun y => Real.log ‖A y‖) =ᶠ[𝓝 z] fun y => Real.log (a y ^ 2 + b y ^ 2) / 2 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy => by
          dsimp only
          have hns' : a y ^ 2 + b y ^ 2 = ‖A y‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, b, sq]
          rw [hns', Real.log_pow]; ring
      have hlin_z : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hd_s : HasDerivAt (fun t : ℝ => a (z + (t : ℂ)) ^ 2 + b (z + (t : ℂ)) ^ 2)
          (2 * (a z * dx a z + b z * dx b z)) 0 := by
        have h1 := ((hasDerivAt_x_comp (ha.differentiable smTop_ne_zero z)).congr_deriv (dx_eq_fderiv (ha.differentiable smTop_ne_zero z)).symm).pow 2
        have h2 := ((hasDerivAt_x_comp (hb.differentiable smTop_ne_zero z)).congr_deriv (dx_eq_fderiv (hb.differentiable smTop_ne_zero z)).symm).pow 2
        exact (h1.add h2).congr_deriv (by simp only [Complex.ofReal_zero, add_zero]; ring)
      have hd_l : HasDerivAt (fun t : ℝ => Real.log (a (z + (t : ℂ)) ^ 2 + b (z + (t : ℂ)) ^ 2) / 2)
          ((a z * dx a z + b z * dx b z) / (a z ^ 2 + b z ^ 2)) 0 :=
        ((hd_s.log (by simpa only [Complex.ofReal_zero, add_zero] using hpos)).div_const 2).congr_deriv (by
          simp only [Complex.ofReal_zero, add_zero]; ring)
      dsimp only [dx]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_z hlin_z)).trans hd_l.deriv
  have hdy_l : dy (fun z => Real.log ‖A z‖) =ᶠ[𝓝 w] fun z => (a z * dy a z + b z * dy b z) / (a z ^ 2 + b z ^ 2) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => by
      have hns : a z ^ 2 + b z ^ 2 = ‖A z‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, b, sq]
      have hpos : a z ^ 2 + b z ^ 2 ≠ 0 := by rw [hns]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne z hz))
      have hev_z : (fun y => Real.log ‖A y‖) =ᶠ[𝓝 z] fun y => Real.log (a y ^ 2 + b y ^ 2) / 2 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy => by
          dsimp only
          have hns' : a y ^ 2 + b y ^ 2 = ‖A y‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, b, sq]
          rw [hns', Real.log_pow]; ring
      have hlin_z : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hd_s : HasDerivAt (fun t : ℝ => a (z + Complex.I * (t : ℂ)) ^ 2 + b (z + Complex.I * (t : ℂ)) ^ 2)
          (2 * (a z * dy a z + b z * dy b z)) 0 := by
        have h1 := ((hasDerivAt_y_comp (ha.differentiable smTop_ne_zero z)).congr_deriv (dy_eq_fderiv (ha.differentiable smTop_ne_zero z)).symm).pow 2
        have h2 := ((hasDerivAt_y_comp (hb.differentiable smTop_ne_zero z)).congr_deriv (dy_eq_fderiv (hb.differentiable smTop_ne_zero z)).symm).pow 2
        exact (h1.add h2).congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring)
      have hd_l : HasDerivAt (fun t : ℝ => Real.log (a (z + Complex.I * (t : ℂ)) ^ 2 + b (z + Complex.I * (t : ℂ)) ^ 2) / 2)
          ((a z * dy a z + b z * dy b z) / (a z ^ 2 + b z ^ 2)) 0 :=
        ((hd_s.log (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hpos)).div_const 2).congr_deriv (by
          simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring)
      dsimp [dy]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_z hlin_z)).trans hd_l.deriv
  have hns_w : a w ^ 2 + b w ^ 2 ≠ 0 := by
    have hns : a w ^ 2 + b w ^ 2 = ‖A w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, b, sq]
    rw [hns]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne w hw))
  have hlin_x : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
    have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
    simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
  have hlin_y : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
    have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
  have hxx : dx (dx (fun z => Real.log ‖A z‖)) w =
      ((dx a w ^ 2 + a w * dx (dx a) w + dx b w ^ 2 + b w * dx (dx b) w) * (a w ^ 2 + b w ^ 2) -
        2 * (a w * dx a w + b w * dx b w) ^ 2) / (a w ^ 2 + b w ^ 2) ^ 2 := by
    have hax := (hasDerivAt_x_comp (ha.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (ha.differentiable smTop_ne_zero w)).symm
    have haxx := (hasDerivAt_x_comp ((contDiff_dx ha).differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv ((contDiff_dx ha).differentiable smTop_ne_zero w)).symm
    have hbx := (hasDerivAt_x_comp (hb.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hb.differentiable smTop_ne_zero w)).symm
    have hbxx := (hasDerivAt_x_comp ((contDiff_dx hb).differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv ((contDiff_dx hb).differentiable smTop_ne_zero w)).symm
    have hnum := (hax.mul haxx).add (hbx.mul hbxx)
    have hden := (hax.pow 2).add (hbx.pow 2)
    have hq := (hnum.div hden (by change a (w + ((0 : ℝ) : ℂ)) ^ 2 + b (w + ((0 : ℝ) : ℂ)) ^ 2 ≠ 0; simpa only [Complex.ofReal_zero, add_zero] using hns_w)).deriv
    dsimp only [dx]
    refine (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hdx_l hlin_x)).trans ?_
    refine hq.trans ?_
    change (((dx a w * dx a (w + ((0 : ℝ) : ℂ)) + a (w + ((0 : ℝ) : ℂ)) * dx (dx a) w +
        (dx b w * dx b (w + ((0 : ℝ) : ℂ)) + b (w + ((0 : ℝ) : ℂ)) * dx (dx b) w)) *
        (a (w + ((0 : ℝ) : ℂ)) ^ 2 + b (w + ((0 : ℝ) : ℂ)) ^ 2) -
        (a (w + ((0 : ℝ) : ℂ)) * dx a (w + ((0 : ℝ) : ℂ)) + b (w + ((0 : ℝ) : ℂ)) * dx b (w + ((0 : ℝ) : ℂ))) *
        (((2 : ℕ) : ℝ) * a (w + ((0 : ℝ) : ℂ)) ^ (2 - 1) * dx a w +
          ((2 : ℕ) : ℝ) * b (w + ((0 : ℝ) : ℂ)) ^ (2 - 1) * dx b w)) /
        (a (w + ((0 : ℝ) : ℂ)) ^ 2 + b (w + ((0 : ℝ) : ℂ)) ^ 2) ^ 2) = _
    simp only [Complex.ofReal_zero, add_zero, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    change _ = ((dx a w ^ 2 + a w * dx (dx a) w + dx b w ^ 2 + b w * dx (dx b) w) * (a w ^ 2 + b w ^ 2) -
        2 * (a w * dx a w + b w * dx b w) ^ 2) / (a w ^ 2 + b w ^ 2) ^ 2
    ring
  have hyy : dy (dy (fun z => Real.log ‖A z‖)) w =
      ((dy a w ^ 2 + a w * dy (dy a) w + dy b w ^ 2 + b w * dy (dy b) w) * (a w ^ 2 + b w ^ 2) -
        2 * (a w * dy a w + b w * dy b w) ^ 2) / (a w ^ 2 + b w ^ 2) ^ 2 := by
    have hay := (hasDerivAt_y_comp (ha.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (ha.differentiable smTop_ne_zero w)).symm
    have hayy := (hasDerivAt_y_comp ((contDiff_dy ha).differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv ((contDiff_dy ha).differentiable smTop_ne_zero w)).symm
    have hby := (hasDerivAt_y_comp (hb.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hb.differentiable smTop_ne_zero w)).symm
    have hbyy := (hasDerivAt_y_comp ((contDiff_dy hb).differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv ((contDiff_dy hb).differentiable smTop_ne_zero w)).symm
    have hnum := (hay.mul hayy).add (hby.mul hbyy)
    have hden := (hay.pow 2).add (hby.pow 2)
    have hq := (hnum.div hden (by change a (w + Complex.I * ((0 : ℝ) : ℂ)) ^ 2 + b (w + Complex.I * ((0 : ℝ) : ℂ)) ^ 2 ≠ 0; simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hns_w)).deriv
    dsimp only [dy]
    refine (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hdy_l hlin_y)).trans ?_
    refine hq.trans ?_
    change (((dy a w * dy a (w + Complex.I * ((0 : ℝ) : ℂ)) + a (w + Complex.I * ((0 : ℝ) : ℂ)) * dy (dy a) w +
        (dy b w * dy b (w + Complex.I * ((0 : ℝ) : ℂ)) + b (w + Complex.I * ((0 : ℝ) : ℂ)) * dy (dy b) w)) *
        (a (w + Complex.I * ((0 : ℝ) : ℂ)) ^ 2 + b (w + Complex.I * ((0 : ℝ) : ℂ)) ^ 2) -
        (a (w + Complex.I * ((0 : ℝ) : ℂ)) * dy a (w + Complex.I * ((0 : ℝ) : ℂ)) + b (w + Complex.I * ((0 : ℝ) : ℂ)) * dy b (w + Complex.I * ((0 : ℝ) : ℂ))) *
        (((2 : ℕ) : ℝ) * a (w + Complex.I * ((0 : ℝ) : ℂ)) ^ (2 - 1) * dy a w +
          ((2 : ℕ) : ℝ) * b (w + Complex.I * ((0 : ℝ) : ℂ)) ^ (2 - 1) * dy b w)) /
        (a (w + Complex.I * ((0 : ℝ) : ℂ)) ^ 2 + b (w + Complex.I * ((0 : ℝ) : ℂ)) ^ 2) ^ 2) = _
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    change _ = ((dy a w ^ 2 + a w * dy (dy a) w + dy b w ^ 2 + b w * dy (dy b) w) * (a w ^ 2 + b w ^ 2) -
        2 * (a w * dy a w + b w * dy b w) ^ 2) / (a w ^ 2 + b w ^ 2) ^ 2
    ring
  rw [hxx, hyy]
  obtain ⟨hcr1, hcr2⟩ := hcr_pt w hw
  rw [hcr1, hcr2]
  have h1 := hlap_ab.1; have h2 := hlap_ab.2
  field_simp [hns_w]
  linear_combination (a w ^ 2 + b w ^ 2) * (a w * h1 + b w * h2)

end GeoMovingDisc
