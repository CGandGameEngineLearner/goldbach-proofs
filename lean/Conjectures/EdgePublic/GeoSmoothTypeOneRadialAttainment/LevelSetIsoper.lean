import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetIsoperAux

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-! ### 2. Main theorem of JT3: `radInf ell n ≤ en ell U` -/

private lemma hasDerivAt_line_re (z : ℂ) :
    HasDerivAt (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) (1 : ℂ) z.re := by
  have he : (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (z.im : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp) (by simp)
  rw [he]
  exact (hasDerivAt_id z.re).ofReal_comp.add_const ((z.im : ℂ) * Complex.I)

private lemma hasDerivAt_line_im (z : ℂ) :
    HasDerivAt (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) Complex.I z.im := by
  have he : (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) = fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I :=
    funext fun y => Complex.ext (by simp) (by simp)
  rw [he]
  simpa using ((hasDerivAt_id z.im).ofReal_comp.mul_const Complex.I).const_add (z.re : ℂ)

private lemma wind_diff_eq {R t₀ : ℝ} (ht₀ : 0 < t₀)
    (hpt_cd : ContDiff ℝ 1 (fun θ : ℝ => (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
    (W : ℂ → ℂ) (hW : ContDiff ℝ 1 W)
    (hWn : ∀ θ : ℝ, t₀ < ‖W ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
    (θ : ℝ) :
    let pt : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    (starRingEnd ℂ (W (pt θ) / (‖W (pt θ)‖ : ℂ)) *
      deriv (fun t : ℝ => W (pt t) / (‖W (pt t)‖ : ℂ)) θ).im =
    (starRingEnd ℂ (W (pt θ)) * deriv (fun t : ℝ => W (pt t)) θ).im / ‖W (pt θ)‖ ^ 2 := by
  intro pt
  have hpos : 0 < ‖W (pt θ)‖ := lt_trans ht₀ (hWn θ)
  have hWp : HasDerivAt (fun t : ℝ => W (pt t)) (deriv (fun t : ℝ => W (pt t)) θ) θ :=
    (((hW.differentiable one_ne_zero).differentiableAt.comp θ
      (hpt_cd.differentiable one_ne_zero).differentiableAt)).hasDerivAt
  have hns_d : HasDerivAt (fun t : ℝ => ‖W (pt t)‖) (deriv (fun t : ℝ => ‖W (pt t)‖) θ) θ :=
    (((hW.comp hpt_cd).norm ℝ fun φ => norm_pos_iff.mp (lt_trans ht₀ (hWn φ))).differentiable
      one_ne_zero).differentiableAt.hasDerivAt
  have hq_d := hWp.div hns_d.ofReal_comp (Complex.ofReal_ne_zero.mpr hpos.ne')
  set dn : ℝ := deriv (fun t : ℝ => ‖W (pt t)‖) θ
  rw [show (fun t : ℝ => W (pt t) / (‖W (pt t)‖ : ℂ)) =
      (fun t => W (pt t)) / fun t => (‖W (pt t)‖ : ℂ) from rfl, hq_d.deriv]
  have hcalc : starRingEnd ℂ (W (pt θ) / (‖W (pt θ)‖ : ℂ)) *
      ((deriv (fun t : ℝ => W (pt t)) θ * (‖W (pt θ)‖ : ℂ) -
        W (pt θ) * (dn : ℂ)) / ((‖W (pt θ)‖ : ℂ) ^ 2)) =
      (starRingEnd ℂ (W (pt θ)) * deriv (fun t : ℝ => W (pt t)) θ) / ((‖W (pt θ)‖ ^ 2 : ℝ) : ℂ) -
      ((dn / ‖W (pt θ)‖ : ℝ) : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal]
    have hWconj : starRingEnd ℂ (W (pt θ)) * W (pt θ) = (‖W (pt θ)‖ : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj']
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
    linear_combination -(dn : ℂ) * hWconj
  have hdiv_eq : (starRingEnd ℂ (W (pt θ)) * deriv (fun t : ℝ => W (pt t)) θ) / ((‖W (pt θ)‖ ^ 2 : ℝ) : ℂ) =
      (((‖W (pt θ)‖ ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (W (pt θ)) * deriv (fun t : ℝ => W (pt t)) θ) := by
    rw [div_eq_inv_mul]; push_cast; rfl
  rw [hcalc, Complex.sub_im, Complex.ofReal_im, sub_zero, hdiv_eq,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, inv_mul_eq_div]

private lemma pt_d_split {R : ℝ}
    (hpt_der : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      (Complex.I * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) θ)
    (W : ℂ → ℂ) (hW : ContDiff ℝ 1 W) (θ : ℝ) :
    let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    deriv (fun t : ℝ => W ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) θ =
      (-z.im : ℂ) * deriv (fun x : ℝ => W ⟨x, z.im⟩) z.re +
      (z.re : ℂ) * deriv (fun y : ℝ => W ⟨z.re, y⟩) z.im := by
  intro z
  have hfd : HasFDerivAt W (fderiv ℝ W z) z :=
    ((hW.differentiable one_ne_zero).differentiableAt (x := z)).hasFDerivAt
  have h1 : deriv (fun t : ℝ => W ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) θ =
      fderiv ℝ W z (Complex.I * z) :=
    (hfd.comp_hasDerivAt θ (hpt_der θ)).deriv
  have hx_d : deriv (fun x : ℝ => W ⟨x, z.im⟩) z.re = fderiv ℝ W z 1 :=
    (hfd.comp_hasDerivAt z.re (hasDerivAt_line_re z)).deriv
  have hy_d : deriv (fun y : ℝ => W ⟨z.re, y⟩) z.im = fderiv ℝ W z Complex.I :=
    (hfd.comp_hasDerivAt z.im (hasDerivAt_line_im z)).deriv
  have hvec : Complex.I * z = (-z.im : ℝ) • (1 : ℂ) + z.re • Complex.I := by
    apply Complex.ext
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]
  rw [h1, hvec, map_add, map_smul, map_smul, hx_d, hy_d, Complex.real_smul, Complex.real_smul]
  push_cast
  rfl

private lemma unit_circle_contDiff {R t : ℝ} (ht : 0 < t)
    {W : ℂ → ℂ} (hW : ContDiff ℝ 1 W)
    (hWn : ∀ θ : ℝ, t < ‖W ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :
    let pt : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    ContDiff ℝ 1 (fun θ : ℝ => W (pt θ) / (‖W (pt θ)‖ : ℂ)) := by
  intro pt
  have hpt_cd : ContDiff ℝ 1 pt :=
    contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have heq : (fun θ : ℝ => W (pt θ) / (‖W (pt θ)‖ : ℂ)) =
      fun θ : ℝ => (‖W (pt θ)‖)⁻¹ • W (pt θ) := funext fun θ => by
    rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  rw [heq]
  exact (((hW.comp hpt_cd).norm ℝ fun θ => norm_pos_iff.mp (lt_trans ht (hWn θ))).inv
    fun θ => (lt_trans ht (hWn θ)).ne').smul (hW.comp hpt_cd)

private lemma poly_wind_eq {R t₀ t₁ M ε : ℝ} {n : ℤ} {U1 P : ℂ → ℂ}
    (hR : 0 < R) (ht₀ : 0 < t₀) (ht₀1 : t₀ < t₁) (hM_ge1 : 1 ≤ M) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hε_w : ε * (6 * R * M ^ 3 / t₀ ^ 4 + 6 * R * M / t₀ ^ 2) ≤ 1 / 2)
    (hU_cd1 : ContDiff ℝ 1 U1) (hP_cd1 : ContDiff ℝ 1 P)
    (hR_norm : ∀ θ : ℝ, t₁ < ‖U1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
    (hnorm_P : ∀ θ : ℝ, t₀ < ‖P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
    (hR_wind : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ (U1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
          (‖U1 ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ)) *
        deriv (fun t : ℝ => U1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ))) /
          (‖U1 ((R : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ : ℂ)) θ).im =
      2 * Real.pi * (n : ℝ))
    (hM_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖U1 z‖ + ‖deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re‖ +
        ‖deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im‖ ≤ M)
    (hP_app : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖P z - U1 z‖ < ε ∧
      ‖deriv (fun x : ℝ => P ⟨x, z.im⟩) z.re - deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re‖ < ε ∧
      ‖deriv (fun y : ℝ => P ⟨z.re, y⟩) z.im - deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im‖ < ε) :
    let pt : ℝ → ℂ := fun θ => (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ (P (pt θ) / (‖P (pt θ)‖ : ℂ)) *
        deriv (fun t : ℝ => P (pt t) / (‖P (pt t)‖ : ℂ)) θ).im = 2 * Real.pi * (n : ℝ) := by
  intro pt
  have hpt_cd : ContDiff ℝ 1 pt :=
    contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hpt_mem : ∀ θ : ℝ, pt θ ∈ Metric.closedBall (0 : ℂ) R := fun θ => by
    simp only [Metric.mem_closedBall, dist_zero_right, pt, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  have hpt_der : ∀ θ : ℝ, HasDerivAt pt (Complex.I * pt θ) θ := fun θ => by
    have hi : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.const_mul Complex.I
    exact (hi.cexp.const_mul (R : ℂ)).congr_deriv (by dsimp [pt]; ring)
  have ht₁ : 0 < t₁ := lt_trans ht₀ ht₀1
  have hψP_cd := unit_circle_contDiff ht₀ hP_cd1 hnorm_P
  have hψU_cd := unit_circle_contDiff ht₁ hU_cd1 hR_norm
  have hψP_per : P (pt (2 * Real.pi)) / (‖P (pt (2 * Real.pi))‖ : ℂ) =
      P (pt 0) / (‖P (pt 0)‖ : ℂ) := by
    have : pt (2 * Real.pi) = pt 0 := by dsimp [pt]; simp [mul_comm Complex.I, Complex.exp_two_pi_mul_I]
    rw [this]
  have hψP_unit : ∀ θ : ℝ, ‖P (pt θ) / (‖P (pt θ)‖ : ℂ)‖ = 1 := fun θ => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (lt_trans ht₀ (hnorm_P θ)).ne']
  obtain ⟨mP, hmP⟩ := winding_eq_int hψP_cd hψP_unit hψP_per
  have hψU_cont : Continuous (fun θ : ℝ =>
      (starRingEnd ℂ (U1 (pt θ) / (‖U1 (pt θ)‖ : ℂ)) *
        deriv (fun t : ℝ => U1 (pt t) / (‖U1 (pt t)‖ : ℂ)) θ).im) :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp hψU_cd.continuous).mul (hψU_cd.continuous_deriv le_rfl))
  have hψP_cont : Continuous (fun θ : ℝ =>
      (starRingEnd ℂ (P (pt θ) / (‖P (pt θ)‖ : ℂ)) *
        deriv (fun t : ℝ => P (pt t) / (‖P (pt t)‖ : ℂ)) θ).im) :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp hψP_cd.continuous).mul (hψP_cd.continuous_deriv le_rfl))
  have hdiff_pt : ∀ θ : ℝ,
      |(starRingEnd ℂ (P (pt θ) / (‖P (pt θ)‖ : ℂ)) *
          deriv (fun t : ℝ => P (pt t) / (‖P (pt t)‖ : ℂ)) θ).im -
        (starRingEnd ℂ (U1 (pt θ) / (‖U1 (pt θ)‖ : ℂ)) *
          deriv (fun t : ℝ => U1 (pt t) / (‖U1 (pt t)‖ : ℂ)) θ).im| ≤ 1 / 2 := fun θ => by
    rw [wind_diff_eq ht₀ hpt_cd P hP_cd1 hnorm_P θ,
      wind_diff_eq ht₀ hpt_cd U1 hU_cd1 (fun φ => lt_trans ht₀1 (hR_norm φ)) θ]
    set z : ℂ := pt θ
    have hzK : z ∈ Metric.closedBall (0 : ℂ) R := hpt_mem θ
    have hMb := hM_bd z hzK
    have ⟨h0e, hxe, hye⟩ := hP_app z hzK
    have hre_bd : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans (by
      rw [Metric.mem_closedBall, dist_zero_right] at hzK; exact hzK)
    have him_bd : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans (by
      rw [Metric.mem_closedBall, dist_zero_right] at hzK; exact hzK)
    have hUx_le : ‖deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re‖ ≤ M := by
      linarith only [hMb, norm_nonneg (U1 z), norm_nonneg (deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im)]
    have hUy_le : ‖deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im‖ ≤ M := by
      linarith only [hMb, norm_nonneg (U1 z), norm_nonneg (deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re)]
    have hU'_bd : ‖deriv (fun t : ℝ => U1 (pt t)) θ‖ ≤ 2 * R * M := by
      rw [pt_d_split hpt_der U1 hU_cd1 θ]
      have h1 : ‖(-z.im : ℂ) * deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re‖ =
          |z.im| * ‖deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖(z.re : ℂ) * deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im‖ =
          |z.re| * ‖deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 : |z.im| * ‖deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re‖ ≤ R * M :=
        mul_le_mul him_bd hUx_le (norm_nonneg _) hR.le
      have h4 : |z.re| * ‖deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im‖ ≤ R * M :=
        mul_le_mul hre_bd hUy_le (norm_nonneg _) hR.le
      exact (norm_add_le _ _).trans (by rw [h1, h2]; linarith only [h3, h4])
    have hD'_bd : ‖deriv (fun t : ℝ => P (pt t)) θ - deriv (fun t : ℝ => U1 (pt t)) θ‖ ≤ 2 * R * ε := by
      rw [pt_d_split hpt_der P hP_cd1 θ, pt_d_split hpt_der U1 hU_cd1 θ]
      have hsub : ((-z.im : ℂ) * deriv (fun x : ℝ => P ⟨x, z.im⟩) z.re +
            (z.re : ℂ) * deriv (fun y : ℝ => P ⟨z.re, y⟩) z.im) -
          ((-z.im : ℂ) * deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re +
            (z.re : ℂ) * deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im) =
          (-z.im : ℂ) * (deriv (fun x : ℝ => P ⟨x, z.im⟩) z.re -
              deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re) +
          (z.re : ℂ) * (deriv (fun y : ℝ => P ⟨z.re, y⟩) z.im -
              deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im) := by ring
      rw [hsub]
      have h1 : ‖(-z.im : ℂ) * (deriv (fun x : ℝ => P ⟨x, z.im⟩) z.re -
            deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re)‖ =
          |z.im| * ‖deriv (fun x : ℝ => P ⟨x, z.im⟩) z.re -
            deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖(z.re : ℂ) * (deriv (fun y : ℝ => P ⟨z.re, y⟩) z.im -
            deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im)‖ =
          |z.re| * ‖deriv (fun y : ℝ => P ⟨z.re, y⟩) z.im -
            deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h3 := mul_le_mul him_bd hxe.le (norm_nonneg _) hR.le
      have h4 := mul_le_mul hre_bd hye.le (norm_nonneg _) hR.le
      exact (norm_add_le _ _).trans (by rw [h1, h2]; linarith only [h3, h4])
    set aP : ℝ := (starRingEnd ℂ (P z) * deriv (fun t : ℝ => P (pt t)) θ).im
    set aU : ℝ := (starRingEnd ℂ (U1 z) * deriv (fun t : ℝ => U1 (pt t)) θ).im
    have hnP : t₀ < ‖P z‖ := hnorm_P θ
    have hnU : t₀ < ‖U1 z‖ := lt_trans ht₀1 (hR_norm θ)
    have hU_bd : ‖U1 z‖ ≤ M := by
      linarith only [hMb, norm_nonneg (deriv (fun x : ℝ => U1 ⟨x, z.im⟩) z.re),
        norm_nonneg (deriv (fun y : ℝ => U1 ⟨z.re, y⟩) z.im)]
    have hP_bd : ‖P z‖ ≤ M + 1 := by
      have htri := norm_sub_norm_le (P z) (U1 z)
      linarith only [htri, hU_bd, h0e, hε_le1]
    have haU_bd : |aU| ≤ 2 * R * M ^ 2 := by
      calc |aU| ≤ ‖starRingEnd ℂ (U1 z) * deriv (fun t : ℝ => U1 (pt t)) θ‖ := Complex.abs_im_le_norm _
        _ = ‖U1 z‖ * ‖deriv (fun t : ℝ => U1 (pt t)) θ‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ M * (2 * R * M) := mul_le_mul hU_bd hU'_bd (norm_nonneg _) (by positivity)
        _ = 2 * R * M ^ 2 := by ring
    have hda_bd : |aP - aU| ≤ ε * (2 * R * M + 2 * R * (M + 1)) := by
      have h1 : aP - aU = (starRingEnd ℂ (P z - U1 z) * deriv (fun t : ℝ => U1 (pt t)) θ +
          starRingEnd ℂ (P z) * (deriv (fun t : ℝ => P (pt t)) θ -
            deriv (fun t : ℝ => U1 (pt t)) θ)).im := by
        dsimp only [aP, aU]
        rw [← Complex.sub_im]
        congr 1
        rw [map_sub]
        ring
      rw [h1]
      calc _ ≤ ‖starRingEnd ℂ (P z - U1 z) * deriv (fun t : ℝ => U1 (pt t)) θ‖ +
              ‖starRingEnd ℂ (P z) * (deriv (fun t : ℝ => P (pt t)) θ -
                deriv (fun t : ℝ => U1 (pt t)) θ)‖ :=
            (Complex.abs_im_le_norm _).trans (norm_add_le _ _)
        _ = ‖P z - U1 z‖ * ‖deriv (fun t : ℝ => U1 (pt t)) θ‖ +
              ‖P z‖ * ‖deriv (fun t : ℝ => P (pt t)) θ - deriv (fun t : ℝ => U1 (pt t)) θ‖ := by
            simp only [norm_mul, Complex.norm_conj]
        _ ≤ ε * (2 * R * M) + (M + 1) * (2 * R * ε) := by
            refine add_le_add (mul_le_mul h0e.le hU'_bd (norm_nonneg _) hε_pos.le)
              (mul_le_mul hP_bd hD'_bd (norm_nonneg _) (by linarith only [hM_ge1]))
        _ = ε * (2 * R * M + 2 * R * (M + 1)) := by ring
    have hdn_bd : |‖U1 z‖ ^ 2 - ‖P z‖ ^ 2| ≤ ε * (2 * M + 1) := by
      have hsum_pos : 0 < ‖U1 z‖ + ‖P z‖ := by linarith only [hnU, hnP, ht₀]
      rw [show ‖U1 z‖ ^ 2 - ‖P z‖ ^ 2 = (‖U1 z‖ - ‖P z‖) * (‖U1 z‖ + ‖P z‖) by ring,
        abs_mul, abs_of_pos hsum_pos]
      have h1 : |‖U1 z‖ - ‖P z‖| ≤ ε := by
        have htri := abs_norm_sub_norm_le (U1 z) (P z)
        rw [norm_sub_rev] at htri
        linarith only [htri, h0e]
      exact mul_le_mul h1 (by linarith only [hU_bd, hP_bd]) hsum_pos.le hε_pos.le
    have hfrac : |aP / ‖P z‖ ^ 2 - aU / ‖U1 z‖ ^ 2| ≤
        ε * (6 * R * M ^ 3 / t₀ ^ 4 + 6 * R * M / t₀ ^ 2) := by
      have hPne : ‖P z‖ ≠ 0 := (lt_trans ht₀ hnP).ne'
      have hUne : ‖U1 z‖ ≠ 0 := (lt_trans ht₀ hnU).ne'
      rw [show aP / ‖P z‖ ^ 2 - aU / ‖U1 z‖ ^ 2 =
          (aP - aU) / ‖P z‖ ^ 2 + aU * (‖U1 z‖ ^ 2 - ‖P z‖ ^ 2) / (‖P z‖ ^ 2 * ‖U1 z‖ ^ 2) by
        field_simp [hPne, hUne]; ring]
      have ht0_sq : t₀ ^ 2 ≤ ‖P z‖ ^ 2 := pow_le_pow_left₀ ht₀.le hnP.le 2
      have ht0_sqU : t₀ ^ 2 ≤ ‖U1 z‖ ^ 2 := pow_le_pow_left₀ ht₀.le hnU.le 2
      have ht0_4 : t₀ ^ 2 * t₀ ^ 2 ≤ ‖P z‖ ^ 2 * ‖U1 z‖ ^ 2 :=
        mul_le_mul ht0_sq ht0_sqU (by positivity) (by positivity)
      have hterm1 : |aP - aU| / ‖P z‖ ^ 2 ≤ ε * (2 * R * M + 2 * R * (M + 1)) / t₀ ^ 2 :=
        div_le_div₀ (by positivity) hda_bd (by positivity) ht0_sq
      have hterm2 : |aU| * |‖U1 z‖ ^ 2 - ‖P z‖ ^ 2| / (‖P z‖ ^ 2 * ‖U1 z‖ ^ 2) ≤
          (2 * R * M ^ 2) * (ε * (2 * M + 1)) / (t₀ ^ 2 * t₀ ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul haU_bd hdn_bd (abs_nonneg _) (by positivity))
          (by positivity) ht0_4
      have htri : |(aP - aU) / ‖P z‖ ^ 2 +
            aU * (‖U1 z‖ ^ 2 - ‖P z‖ ^ 2) / (‖P z‖ ^ 2 * ‖U1 z‖ ^ 2)| ≤
          |aP - aU| / ‖P z‖ ^ 2 + |aU| * |‖U1 z‖ ^ 2 - ‖P z‖ ^ 2| / (‖P z‖ ^ 2 * ‖U1 z‖ ^ 2) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos (sq_pos_of_pos (lt_trans ht₀ hnP))]
        · rw [abs_div, abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos (lt_trans ht₀ hnP))
            (sq_pos_of_pos (lt_trans ht₀ hnU)))]
      have hrew : ε * (2 * R * M + 2 * R * (M + 1)) / t₀ ^ 2 +
          2 * R * M ^ 2 * (ε * (2 * M + 1)) / (t₀ ^ 2 * t₀ ^ 2) =
          ε * (2 * R * M ^ 2 * (2 * M + 1) / t₀ ^ 4 + (4 * R * M + 2 * R) / t₀ ^ 2) := by ring
      have hnum1 : 2 * R * M ^ 2 * (2 * M + 1) ≤ 6 * R * M ^ 3 := by
        have h : 2 * M + 1 ≤ 3 * M := by linarith only [hM_ge1]
        have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * R * M ^ 2)
        linarith only [this]
      have hnum2 : 4 * R * M + 2 * R ≤ 6 * R * M := by
        have := mul_le_mul_of_nonneg_left hM_ge1 (by positivity : 0 ≤ 2 * R)
        linarith only [this]
      calc _ ≤ ε * (2 * R * M + 2 * R * (M + 1)) / t₀ ^ 2 +
              2 * R * M ^ 2 * (ε * (2 * M + 1)) / (t₀ ^ 2 * t₀ ^ 2) := htri.trans (add_le_add hterm1 hterm2)
        _ = ε * (2 * R * M ^ 2 * (2 * M + 1) / t₀ ^ 4 + (4 * R * M + 2 * R) / t₀ ^ 2) := hrew
        _ ≤ ε * (6 * R * M ^ 3 / t₀ ^ 4 + 6 * R * M / t₀ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (div_le_div_of_nonneg_right hnum1 (by positivity))
                (div_le_div_of_nonneg_right hnum2 (by positivity))) hε_pos.le
    exact hfrac.trans hε_w
  have hdiff_int : |(∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (P (pt θ) / (‖P (pt θ)‖ : ℂ)) *
          deriv (fun t : ℝ => P (pt t) / (‖P (pt t)‖ : ℂ)) θ).im) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ (U1 (pt θ) / (‖U1 (pt θ)‖ : ℂ)) *
          deriv (fun t : ℝ => U1 (pt t) / (‖U1 (pt t)‖ : ℂ)) θ).im)| ≤ Real.pi := by
    have hsub_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ (P (pt θ) / (‖P (pt θ)‖ : ℂ)) *
            deriv (fun t : ℝ => P (pt t) / (‖P (pt t)‖ : ℂ)) θ).im) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (starRingEnd ℂ (U1 (pt θ) / (‖U1 (pt θ)‖ : ℂ)) *
            deriv (fun t : ℝ => U1 (pt t) / (‖U1 (pt t)‖ : ℂ)) θ).im) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((starRingEnd ℂ (P (pt θ) / (‖P (pt θ)‖ : ℂ)) *
            deriv (fun t : ℝ => P (pt t) / (‖P (pt t)‖ : ℂ)) θ).im -
          (starRingEnd ℂ (U1 (pt θ) / (‖U1 (pt θ)‖ : ℂ)) *
            deriv (fun t : ℝ => U1 (pt t) / (‖U1 (pt t)‖ : ℂ)) θ).im) :=
      (intervalIntegral.integral_sub (μ := volume)
        (hψP_cont.intervalIntegrable (a := 0) (b := 2 * Real.pi))
        (hψU_cont.intervalIntegrable (a := 0) (b := 2 * Real.pi))).symm
    rw [hsub_int]
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            |(starRingEnd ℂ (P (pt θ) / (‖P (pt θ)‖ : ℂ)) *
              deriv (fun t : ℝ => P (pt t) / (‖P (pt t)‖ : ℂ)) θ).im -
            (starRingEnd ℂ (U1 (pt θ) / (‖U1 (pt θ)‖ : ℂ)) *
              deriv (fun t : ℝ => U1 (pt t) / (‖U1 (pt t)‖ : ℂ)) θ).im| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) :=
          intervalIntegral.integral_mono_on (by positivity)
            ((hψP_cont.sub hψU_cont).abs.intervalIntegrable _ _) (intervalIntegrable_const) fun θ _ => hdiff_pt θ
      _ = Real.pi := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have hmP' : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ (P (pt θ) / (‖P (pt θ)‖ : ℂ)) *
        deriv (fun t : ℝ => P (pt t) / (‖P (pt t)‖ : ℂ)) θ).im = 2 * Real.pi * (mP : ℝ) := hmP
  rw [hmP', hR_wind] at hdiff_int
  have hmn_abs : |(mP : ℝ) - (n : ℝ)| < 1 := by
    have : 2 * Real.pi * |(mP : ℝ) - (n : ℝ)| ≤ Real.pi := by
      rw [show 2 * Real.pi * (mP : ℝ) - 2 * Real.pi * (n : ℝ) = 2 * Real.pi * ((mP : ℝ) - (n : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff_int
      exact hdiff_int
    nlinarith [Real.pi_pos]
  have hmn : mP = n := by
    have : |mP - n| < 1 := by exact_mod_cast hmn_abs
    rw [abs_lt] at this
    omega
  rw [hmn] at hmP'
  exact hmP'

private lemma cov_deriv_re {W : ℂ → ℂ} (hW : ContDiff ℝ 1 W) (z : ℂ) :
    deriv (fun t : ℝ => W (z + (t : ℂ))) 0 = deriv (fun x : ℝ => W ⟨x, z.im⟩) z.re := by
  have hfd : HasFDerivAt W (fderiv ℝ W z) z :=
    ((hW.differentiable one_ne_zero).differentiableAt (x := z)).hasFDerivAt
  have hfd0 : HasFDerivAt W (fderiv ℝ W z) (z + ((0 : ℝ) : ℂ)) := by simpa using hfd
  have h0 : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 :=
    (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
  have hL : deriv (fun t : ℝ => W (z + (t : ℂ))) 0 = fderiv ℝ W z 1 :=
    (hfd0.comp_hasDerivAt 0 h0).deriv
  have hR : deriv (fun x : ℝ => W ⟨x, z.im⟩) z.re = fderiv ℝ W z 1 :=
    (hfd.comp_hasDerivAt z.re (hasDerivAt_line_re z)).deriv
  rw [hL, hR]

private lemma cov_deriv_im {W : ℂ → ℂ} (hW : ContDiff ℝ 1 W) (z : ℂ) :
    deriv (fun t : ℝ => W (z + Complex.I * (t : ℂ))) 0 = deriv (fun y : ℝ => W ⟨z.re, y⟩) z.im := by
  have hfd : HasFDerivAt W (fderiv ℝ W z) z :=
    ((hW.differentiable one_ne_zero).differentiableAt (x := z)).hasFDerivAt
  have hfd0 : HasFDerivAt W (fderiv ℝ W z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by simpa using hfd
  have h0 : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
  have hL : deriv (fun t : ℝ => W (z + Complex.I * (t : ℂ))) 0 = fderiv ℝ W z Complex.I :=
    (hfd0.comp_hasDerivAt 0 h0).deriv
  have hR : deriv (fun y : ℝ => W ⟨z.re, y⟩) z.im = fderiv ℝ W z Complex.I :=
    (hfd.comp_hasDerivAt z.im (hasDerivAt_line_im z)).deriv
  rw [hL, hR]

private lemma hasDerivAt_shift_im (z : ℂ) :
    HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) (Complex.I * 1) 0 := h1.const_mul Complex.I
  rw [mul_one] at h2
  exact h2.const_add z

private lemma cont_deriv_shift_re {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiff ℝ 1 f) :
    Continuous (fun z : ℂ => deriv (fun t : ℝ => f (z + (t : ℂ))) 0) := by
  have heq : (fun z : ℂ => deriv (fun t : ℝ => f (z + (t : ℂ))) 0) = fun z => fderiv ℝ f z 1 :=
    funext fun z => by
      have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
        ((hf.differentiable one_ne_zero).differentiableAt (x := z)).hasFDerivAt
      have hfd0 : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ)) := by simpa using hfd
      exact (hfd0.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z)).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma cont_deriv_shift_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiff ℝ 1 f) :
    Continuous (fun z : ℂ => deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0) := by
  have heq : (fun z : ℂ => deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0) = fun z => fderiv ℝ f z Complex.I :=
    funext fun z => by
      have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
        ((hf.differentiable one_ne_zero).differentiableAt (x := z)).hasFDerivAt
      have hfd0 : HasFDerivAt f (fderiv ℝ f z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by simpa using hfd
      exact (hfd0.comp_hasDerivAt 0 (hasDerivAt_shift_im z)).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ E Complex.I).continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma dens_cont_of_cd1 {ell : ℝ} {P : ℂ → ℂ} {A1 A2 : ℂ → ℝ}
    (hP_cd1 : ContDiff ℝ 1 P) (hA1_cd1 : ContDiff ℝ 1 A1) (hA2_cd1 : ContDiff ℝ 1 A2) :
    Continuous (dens ell (P, A1, A2)) := by
  have hP_re : Continuous (fun z : ℂ => deriv (fun t : ℝ => P (z + (t : ℂ))) 0) :=
    cont_deriv_shift_re hP_cd1
  have hP_im : Continuous (fun z : ℂ => deriv (fun t : ℝ => P (z + Complex.I * (t : ℂ))) 0) :=
    cont_deriv_shift_im hP_cd1
  have hcx : Continuous (covX (P, A1, A2)) :=
    hP_re.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hA1_cd1.continuous)).mul hP_cd1.continuous)
  have hcy : Continuous (covY (P, A1, A2)) :=
    hP_im.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hA2_cd1.continuous)).mul hP_cd1.continuous)
  have hdx2 : Continuous (dx A2) := cont_deriv_shift_re hA2_cd1
  have hdy1 : Continuous (dy A1) := cont_deriv_shift_im hA1_cd1
  have hB : Continuous (magB (P, A1, A2)) := hdx2.sub hdy1
  unfold dens
  exact (((((hcx.norm.pow 2).add (hcy.norm.pow 2)).add (hB.pow 2)).add
    ((continuous_const.mul ((continuous_const.sub (hP_cd1.continuous.norm.pow 2)).pow 2)).div_const 4)).div_const 2)

private lemma poly_energy_cmp {ell R M ε η : ℝ} {U : Field} {P : ℂ → ℂ}
    (hell : 0 < ell) (hR : 0 < R) (hM_ge1 : 1 ≤ M) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hε_en : ε * (4 * (1 + M) ^ 3 + 4 * ell * (1 + M) ^ 3) ≤ η / (2 * Real.pi * R ^ 2))
    (hη : 0 < η)
    (hU_cd1 : ContDiff ℝ 1 U.1) (hA1_cd1 : ContDiff ℝ 1 U.2.1) (hA2_cd1 : ContDiff ℝ 1 U.2.2)
    (hP_cd1 : ContDiff ℝ 1 P) (hden : Integrable (dens ell U))
    (hM_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖U.1 z‖ + |U.2.1 z| + |U.2.2 z| +
        ‖deriv (fun x : ℝ => U.1 ⟨x, z.im⟩) z.re‖ +
        ‖deriv (fun y : ℝ => U.1 ⟨z.re, y⟩) z.im‖ ≤ M)
    (hP_app : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖P z - U.1 z‖ < ε ∧
      ‖deriv (fun x : ℝ => P ⟨x, z.im⟩) z.re - deriv (fun x : ℝ => U.1 ⟨x, z.im⟩) z.re‖ < ε ∧
      ‖deriv (fun y : ℝ => P ⟨z.re, y⟩) z.im - deriv (fun y : ℝ => U.1 ⟨z.re, y⟩) z.im‖ < ε) :
    ∫ z in Metric.ball (0 : ℂ) R, dens ell (P, U.2.1, U.2.2) z ≤ en ell U + η := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  have hK_cpt : IsCompact K := isCompact_closedBall 0 R
  let C_en : ℝ := 4 * (1 + M) ^ 3 + 4 * ell * (1 + M) ^ 3
  have hcov_bound : ∀ (w1 w2 dw1 dw2 : ℂ) (A : ℝ),
      ‖w1‖ + |A| + ‖dw1‖ ≤ M → ‖w2 - w1‖ < ε → ‖dw2 - dw1‖ < ε →
      ‖dw2 - Complex.I * (A : ℂ) * w2‖ ^ 2 - ‖dw1 - Complex.I * (A : ℂ) * w1‖ ^ 2 ≤
        ε * (2 * (1 + M) ^ 3) := fun w1 w2 dw1 dw2 A hMb h0e hde => by
    have hA_le : |A| ≤ M := by linarith only [hMb, norm_nonneg w1, norm_nonneg dw1]
    have hw1_le : ‖w1‖ ≤ M := by linarith only [hMb, abs_nonneg A, norm_nonneg dw1]
    have hdw1_le : ‖dw1‖ ≤ M := by linarith only [hMb, abs_nonneg A, norm_nonneg w1]
    have hd : ‖(dw2 - Complex.I * (A : ℂ) * w2) - (dw1 - Complex.I * (A : ℂ) * w1)‖ ≤ ε * (1 + M) := by
      have heq : (dw2 - Complex.I * (A : ℂ) * w2) - (dw1 - Complex.I * (A : ℂ) * w1) =
          (dw2 - dw1) - Complex.I * (A : ℂ) * (w2 - w1) := by ring
      rw [heq]
      have hterm : ‖Complex.I * (A : ℂ) * (w2 - w1)‖ = |A| * ‖w2 - w1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hprod : |A| * ‖w2 - w1‖ ≤ M * ε := mul_le_mul hA_le h0e.le (norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans (by rw [hterm]; linarith only [hde, hprod])
    have hu_bd : ‖dw1 - Complex.I * (A : ℂ) * w1‖ ≤ M + M ^ 2 := by
      have hterm : ‖Complex.I * (A : ℂ) * w1‖ = |A| * ‖w1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hprod : |A| * ‖w1‖ ≤ M * M := mul_le_mul hA_le hw1_le (norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans (by rw [hterm]; linarith only [hdw1_le, hprod])
    set c1 := ‖dw1 - Complex.I * (A : ℂ) * w1‖
    set c2 := ‖dw2 - Complex.I * (A : ℂ) * w2‖
    have hdiff_c : c2 - c1 ≤ ε * (1 + M) := (norm_sub_norm_le _ _).trans hd
    have hc2_le : c2 ≤ c1 + ε * (1 + M) := by linarith only [hdiff_c]
    have hsum_bd : c2 + c1 ≤ 2 * (1 + M) ^ 2 := by
      have h2 : ε * (1 + M) ≤ 1 + M := by nlinarith only [hε_le1, hM_ge1]
      have hsq1 : (1 + M) ^ 2 = 1 + 2 * M + M ^ 2 := by ring
      linarith only [hc2_le, hu_bd, h2, hsq1, hM_ge1]
    have hsq : c2 ^ 2 - c1 ^ 2 = (c2 - c1) * (c2 + c1) := by ring
    rw [hsq]
    exact (mul_le_mul hdiff_c hsum_bd (by positivity) (by positivity)).trans_eq (by ring)
  have hd_pt : ∀ z ∈ Metric.ball (0 : ℂ) R, dens ell (P, U.2.1, U.2.2) z ≤ dens ell U z + ε * C_en := fun z hz => by
    have hzK : z ∈ K := Metric.ball_subset_closedBall hz
    have ⟨h0e, hxe, hye⟩ := hP_app z hzK
    have hMb := hM_bd z hzK
    have hcx_eq : ∀ (W : ℂ → ℂ), ContDiff ℝ 1 W →
        covX (W, U.2.1, U.2.2) z = deriv (fun x : ℝ => W ⟨x, z.im⟩) z.re - Complex.I * (U.2.1 z : ℂ) * W z :=
      fun W hW => by unfold covX; rw [cov_deriv_re hW z]
    have hcy_eq : ∀ (W : ℂ → ℂ), ContDiff ℝ 1 W →
        covY (W, U.2.1, U.2.2) z = deriv (fun y : ℝ => W ⟨z.re, y⟩) z.im - Complex.I * (U.2.2 z : ℂ) * W z :=
      fun W hW => by unfold covY; rw [cov_deriv_im hW z]
    have hx : ‖covX (P, U.2.1, U.2.2) z‖ ^ 2 - ‖covX U z‖ ^ 2 ≤ ε * (2 * (1 + M) ^ 3) := by
      rw [hcx_eq P hP_cd1, show covX U z = covX (U.1, U.2.1, U.2.2) z from rfl, hcx_eq U.1 hU_cd1]
      exact hcov_bound (U.1 z) (P z) _ _ (U.2.1 z)
        (by linarith only [hMb, abs_nonneg (U.2.2 z), norm_nonneg (deriv (fun y : ℝ => U.1 ⟨z.re, y⟩) z.im)])
        h0e hxe
    have hy : ‖covY (P, U.2.1, U.2.2) z‖ ^ 2 - ‖covY U z‖ ^ 2 ≤ ε * (2 * (1 + M) ^ 3) := by
      rw [hcy_eq P hP_cd1, show covY U z = covY (U.1, U.2.1, U.2.2) z from rfl, hcy_eq U.1 hU_cd1]
      exact hcov_bound (U.1 z) (P z) _ _ (U.2.2 z)
        (by linarith only [hMb, abs_nonneg (U.2.1 z), norm_nonneg (deriv (fun x : ℝ => U.1 ⟨x, z.im⟩) z.re)])
        h0e hye
    have hp : ell * ((1 - ‖P z‖ ^ 2) ^ 2 - (1 - ‖U.1 z‖ ^ 2) ^ 2) / 4 ≤ ε * (4 * ell * (1 + M) ^ 3) := by
      have hU_bd : ‖U.1 z‖ ≤ M := by
        linarith only [hMb, abs_nonneg (U.2.1 z), abs_nonneg (U.2.2 z),
          norm_nonneg (deriv (fun x : ℝ => U.1 ⟨x, z.im⟩) z.re),
          norm_nonneg (deriv (fun y : ℝ => U.1 ⟨z.re, y⟩) z.im)]
      have hP_bd : ‖P z‖ ≤ M + 1 := by
        have htri := norm_sub_norm_le (P z) (U.1 z); linarith only [htri, hU_bd, h0e, hε_le1]
      have hdn : |‖P z‖ ^ 2 - ‖U.1 z‖ ^ 2| ≤ ε * (2 * M + 1) := by
        have hsum_nn : 0 ≤ ‖P z‖ + ‖U.1 z‖ := by positivity
        rw [show ‖P z‖ ^ 2 - ‖U.1 z‖ ^ 2 = (‖P z‖ - ‖U.1 z‖) * (‖P z‖ + ‖U.1 z‖) by ring,
          abs_mul, abs_of_nonneg hsum_nn]
        have htri := abs_norm_sub_norm_le (P z) (U.1 z)
        exact mul_le_mul (htri.trans h0e.le) (by linarith only [hU_bd, hP_bd]) hsum_nn hε_pos.le
      have hsum_w : |2 - ‖P z‖ ^ 2 - ‖U.1 z‖ ^ 2| ≤ 2 * (1 + M) ^ 2 := by
        have h1 : ‖P z‖ ^ 2 ≤ (M + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP_bd 2
        have h2 : ‖U.1 z‖ ^ 2 ≤ (M + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hU_bd]) 2
        have h3 : (1 : ℝ) ≤ (1 + M) ^ 2 := by nlinarith only [hM_ge1]
        rw [abs_le]
        constructor <;> linarith only [h1, h2, h3, sq_nonneg ‖P z‖, sq_nonneg ‖U.1 z‖]
      have hsq_diff : |(1 - ‖P z‖ ^ 2) ^ 2 - (1 - ‖U.1 z‖ ^ 2) ^ 2| ≤ ε * (16 * (1 + M) ^ 3) := by
        rw [show (1 - ‖P z‖ ^ 2) ^ 2 - (1 - ‖U.1 z‖ ^ 2) ^ 2 =
          (‖U.1 z‖ ^ 2 - ‖P z‖ ^ 2) * (2 - ‖P z‖ ^ 2 - ‖U.1 z‖ ^ 2) by ring, abs_mul, abs_sub_comm]
        have hmul := mul_le_mul hdn hsum_w (abs_nonneg _) (by positivity)
        have hcoef : 2 * M + 1 ≤ 8 * (1 + M) := by linarith only [hM_ge1]
        have hmul2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef hε_pos.le) (by positivity : 0 ≤ 2 * (1 + M) ^ 2)
        linarith only [hmul, hmul2]
      have hle_abs := (le_abs_self _).trans hsq_diff
      have := mul_le_mul_of_nonneg_left hle_abs (by positivity : 0 ≤ ell / 4)
      linarith only [this]
    unfold dens; dsimp only [C_en]
    have hB : magB (P, U.2.1, U.2.2) z = magB U z := rfl
    have hnn1 : 0 ≤ ε * (1 + M) ^ 3 := by positivity
    have hnn2 : 0 ≤ ε * ell * (1 + M) ^ 3 := by positivity
    rw [hB]
    linarith only [hx, hy, hp, hnn1, hnn2]
  have hP_cont_d : Continuous (dens ell (P, U.2.1, U.2.2)) :=
    dens_cont_of_cd1 hP_cd1 hA1_cd1 hA2_cd1
  have hvol_ball : (volume (Metric.ball (0 : ℂ) R)).toReal = Real.pi * R ^ 2 := by
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
  have hball_fin : volume (Metric.ball (0 : ℂ) R) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hle := setIntegral_mono_on
    ((hP_cont_d.continuousOn.integrableOn_compact hK_cpt).mono_set Metric.ball_subset_closedBall)
    (hden.integrableOn.add (integrableOn_const (C := ε * C_en) (hs := hball_fin)))
    Metric.isOpen_ball.measurableSet hd_pt
  dsimp only [Pi.add_apply] at hle
  rw [integral_add hden.integrableOn (integrableOn_const (C := ε * C_en) (hs := hball_fin)),
    setIntegral_const, smul_eq_mul, Measure.real_def, hvol_ball] at hle
  have hball_le_en : ∫ z in Metric.ball (0 : ℂ) R, dens ell U z ≤ en ell U :=
    setIntegral_le_integral hden (Eventually.of_forall fun z => by unfold dens; positivity [hell])
  have herr_le : Real.pi * R ^ 2 * (ε * C_en) ≤ η := by
    have h1 := mul_le_mul_of_nonneg_left hε_en (by positivity : 0 ≤ Real.pi * R ^ 2)
    have heq : Real.pi * R ^ 2 * (η / (2 * Real.pi * R ^ 2)) = η / 2 := by
      field_simp [Real.pi_pos.ne', hR.ne']
    linarith only [h1, heq, hη]
  linarith only [hle, hball_le_en, herr_le]

theorem radInf_le_en {ell : ℝ} (hell : 0 < ell) (hell1 : ell < 1) {n : ℤ} (hn : 0 < n)
    {U : Field} (hok : okS U) (hden : Integrable (dens ell U))
    (hdeg_int : Integrable (degreeDensity U)) (hdeg : deg U = (n : ℝ)) :
    radInf ell n ≤ en ell U := by
  have hstep : ∀ t₀ : ℝ, 0 < t₀ → t₀ < 1 → ∀ η : ℝ, 0 < η →
      t₀ ^ 2 * radInf ell n ≤ en ell U + η := by
    intro t₀ ht₀ ht₀1 η hη
    let t₁ : ℝ := (1 + t₀) / 2
    have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith
    have ht₁1 : t₁ < 1 := by dsimp [t₁]; linarith
    have ht₀_lt_t₁ : t₀ < t₁ := by dsimp [t₁]; linarith
    obtain ⟨R, hR1, _, hR_norm, hR_wind⟩ :=
      exists_good_circle hell hn hok hden hdeg_int hdeg ht₁ ht₁1 1
    have hR : 0 < R := lt_of_lt_of_le one_pos ((le_max_right 1 1).trans hR1)
    let K : Set ℂ := Metric.closedBall (0 : ℂ) R
    have hK_cpt : IsCompact K := isCompact_closedBall 0 R
    have hU_cd1 : ContDiff ℝ 1 U.1 := hok.1.of_le (WithTop.coe_le_coe.mpr le_top)
    have hA1_cd1 : ContDiff ℝ 1 U.2.1 := hok.2.1.of_le (WithTop.coe_le_coe.mpr le_top)
    have hA2_cd1 : ContDiff ℝ 1 U.2.2 := hok.2.2.of_le (WithTop.coe_le_coe.mpr le_top)
    have hdx_cont : Continuous (fun z : ℂ => deriv (fun x : ℝ => U.1 ⟨x, z.im⟩) z.re) := by
      have heq : (fun z : ℂ => deriv (fun x : ℝ => U.1 ⟨x, z.im⟩) z.re) = fun z => fderiv ℝ U.1 z 1 :=
        funext fun z => ((hU_cd1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt
          z.re (hasDerivAt_line_re z)).deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hU_cd1.continuous_fderiv one_ne_zero)
    have hdy_cont : Continuous (fun z : ℂ => deriv (fun y : ℝ => U.1 ⟨z.re, y⟩) z.im) := by
      have heq : (fun z : ℂ => deriv (fun y : ℝ => U.1 ⟨z.re, y⟩) z.im) = fun z => fderiv ℝ U.1 z Complex.I :=
        funext fun z => ((hU_cd1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt
          z.im (hasDerivAt_line_im z)).deriv
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hU_cd1.continuous_fderiv one_ne_zero)
    obtain ⟨M0, hM0⟩ := hK_cpt.exists_bound_of_continuousOn
      (((((hU_cd1.continuous.norm.add hA1_cd1.continuous.abs).add hA2_cd1.continuous.abs).add
        hdx_cont.norm).add hdy_cont.norm).continuousOn (s := K))
    let M : ℝ := max M0 1
    have hM_ge1 : 1 ≤ M := le_max_right M0 1
    have hM_bd : ∀ z ∈ K, ‖U.1 z‖ + |U.2.1 z| + |U.2.2 z| +
        ‖deriv (fun x : ℝ => U.1 ⟨x, z.im⟩) z.re‖ + ‖deriv (fun y : ℝ => U.1 ⟨z.re, y⟩) z.im‖ ≤ M := fun z hz =>
      le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact (hM0 z hz).trans (le_max_left M0 1))
    let C_en : ℝ := 4 * (1 + M) ^ 3 + 4 * ell * (1 + M) ^ 3
    have hCen_pos : 0 < C_en := by have hM0' : 0 < M := lt_of_lt_of_le one_pos hM_ge1; positivity
    let C_w : ℝ := 6 * R * M ^ 3 / t₀ ^ 4 + 6 * R * M / t₀ ^ 2
    have hCw_pos : 0 < C_w := by have hM0' : 0 < M := lt_of_lt_of_le one_pos hM_ge1; positivity
    let ε : ℝ := min (min 1 ((t₁ - t₀) / 2)) (min (η / (2 * Real.pi * R ^ 2 * C_en)) (1 / (2 * C_w)))
    have hε_pos : 0 < ε :=
      lt_min (lt_min one_pos (by linarith only [ht₀_lt_t₁])) (lt_min (by positivity) (by positivity))
    have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hε_norm : ε < t₁ - t₀ :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith only [ht₀_lt_t₁])
    have hε_en : ε * C_en ≤ η / (2 * Real.pi * R ^ 2) := by
      have h1 : ε ≤ η / (2 * Real.pi * R ^ 2 * C_en) := (min_le_right _ _).trans (min_le_left _ _)
      calc ε * C_en ≤ η / (2 * Real.pi * R ^ 2 * C_en) * C_en := mul_le_mul_of_nonneg_right h1 hCen_pos.le
        _ = η / (2 * Real.pi * R ^ 2) := by field_simp [Real.pi_pos.ne', hR.ne', hCen_pos.ne']
    have hε_w : ε * C_w ≤ 1 / 2 := by
      have h1 : ε ≤ 1 / (2 * C_w) := (min_le_right _ _).trans (min_le_right _ _)
      calc ε * C_w ≤ 1 / (2 * C_w) * C_w := mul_le_mul_of_nonneg_right h1 hCw_pos.le
        _ = 1 / 2 := by field_simp [hCw_pos.ne']
    obtain ⟨pRe, pIm, hP_cd, hP_app⟩ := exists_poly_C1_approx_complex hok.1 hR hε_pos
    let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
    have hP_cd1 : ContDiff ℝ 1 P := hP_cd.of_le (by norm_num)
    have hbd_P : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 →
        t₀ ^ 2 < poly2Eval pRe p ^ 2 + poly2Eval pIm p ^ 2 := fun p _ hR' => by
      let z : ℂ := ⟨p.1, p.2⟩
      have hzn : ‖z‖ = R := by
        have hsq : ‖z‖ ^ 2 = R ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [z]; linarith only [hR']
        nlinarith only [hsq, norm_nonneg z, hR]
      have hz_mem : z ∈ K := by simp [K, Metric.mem_closedBall, dist_zero_right, hzn]
      have hU_gt : t₁ < ‖U.1 z‖ := by
        have hz_eq : z = (R : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I z
          rw [hzn, mul_comm (Complex.arg z : ℂ) Complex.I] at h1; exact h1.symm
        rw [hz_eq]; exact hR_norm (Complex.arg z)
      have hP_gt : t₀ < ‖P z‖ := by
        have hd : ‖P z - U.1 z‖ < ε := (hP_app z hz_mem).1
        have htri := norm_sub_norm_le (U.1 z) (P z)
        rw [norm_sub_rev] at htri
        linarith only [hU_gt, hd, htri, hε_norm]
      have hns : ‖P z‖ ^ 2 = poly2Eval pRe p ^ 2 + poly2Eval pIm p ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [P, z]; ring
      rw [← hns]
      exact pow_lt_pow_left₀ hP_gt ht₀.le two_ne_zero
    have hnorm_P_pt : ∀ θ : ℝ, t₀ < ‖P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := fun θ => by
      let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hz_mem : z ∈ K := by
        simp only [K, Metric.mem_closedBall, dist_zero_right, z, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hR.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
      have hd : ‖P z - U.1 z‖ < ε := (hP_app z hz_mem).1
      have htri := norm_sub_norm_le (U.1 z) (P z)
      rw [norm_sub_rev] at htri
      linarith only [hR_norm θ, hd, htri, hε_norm]
    have hwind_P := poly_wind_eq hR ht₀ ht₀_lt_t₁ hM_ge1 hε_pos hε_le1 hε_w
      hU_cd1 hP_cd1 hR_norm hnorm_P_pt hR_wind
      (fun z hz => by linarith only [hM_bd z hz, abs_nonneg (U.2.1 z), abs_nonneg (U.2.2 z)])
      hP_app
    have hE_cmp := poly_energy_cmp hell hR hM_ge1 hε_pos hε_le1 hε_en hη
      hU_cd1 hA1_cd1 hA2_cd1 hP_cd1 hden hM_bd hP_app
    exact (poly_disk_lower_bound hell hell1 hn hok.2.1 hok.2.2 hR ht₀ ht₀1 hbd_P hwind_P).trans hE_cmp
  have hno_eta : ∀ t₀ : ℝ, 0 < t₀ → t₀ < 1 → t₀ ^ 2 * radInf ell n ≤ en ell U := fun t₀ ht₀ ht₀1 =>
    le_of_forall_pos_le_add fun η hη => hstep t₀ ht₀ ht₀1 η hη
  have htend1 : Tendsto (fun t₀ : ℝ => t₀ ^ 2 * radInf ell n) (nhdsWithin 1 (Iio 1)) (nhds (radInf ell n)) := by
    have hc : Continuous (fun t₀ : ℝ => t₀ ^ 2 * radInf ell n) := (continuous_id.pow 2).mul continuous_const
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend1 (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t₀ ht₀
    exact hno_eta t₀ ht₀.1 ht₀.2)

end GeoSmoothTypeOne
