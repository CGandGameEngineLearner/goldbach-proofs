import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.LocalBounds

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

private lemma caccioppoli_cutoff_grad {st : ℝ → ℝ} {M : ℝ} (hM_pos : 0 < M)
    (hst_cd : ContDiff ℝ 1 st) (hst_deriv_bd : ∀ t : ℝ, |deriv st t| ≤ M)
    (y w : ℂ) (hw : w ∈ Metric.ball y 4) :
    let χ : ℂ → ℝ := fun z => st ((16 - ((z - y).re ^ 2 + (z - y).im ^ 2)) / 7)
    dx χ w ^ 2 + dy χ w ^ 2 ≤ (2 * M) ^ 2 := by
  intro χ
  have hnm : ‖w - y‖ < 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hsq : (w - y).re ^ 2 + (w - y).im ^ 2 ≤ 16 := by
    have : ‖w - y‖ ^ 2 ≤ 16 := by nlinarith only [hnm, norm_nonneg (w - y)]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  set arg := (16 - ((w - y).re ^ 2 + (w - y).im ^ 2)) / 7
  have hdx_χ : dx χ w = deriv st arg * (-2 * (w - y).re / 7) := by
    have ha_eq : (fun t : ℝ => (16 - ((w + (t : ℂ) - y).re ^ 2 + (w + (t : ℂ) - y).im ^ 2)) / 7) =
        fun t : ℝ => (16 - (((w - y).re + t) ^ 2 + (w - y).im ^ 2)) / 7 :=
      funext fun t => by simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.add_im, Complex.sub_im, Complex.ofReal_im]; ring
    have ha : HasDerivAt (fun t : ℝ => (16 - ((w + (t : ℂ) - y).re ^ 2 + (w + (t : ℂ) - y).im ^ 2)) / 7)
        (-2 * (w - y).re / 7) 0 := by
      rw [ha_eq]
      exact (((hasDerivAt_const (0 : ℝ) 16).sub ((((hasDerivAt_id (0 : ℝ)).const_add (w - y).re).pow 2).add_const ((w - y).im ^ 2))).div_const 7).congr_deriv (by norm_num)
    have hst' : HasDerivAt st (deriv st arg) ((16 - ((w + ((0 : ℝ) : ℂ) - y).re ^ 2 + (w + ((0 : ℝ) : ℂ) - y).im ^ 2)) / 7) := by
      rw [Complex.ofReal_zero, add_zero]; exact (hst_cd.differentiable one_ne_zero arg).hasDerivAt
    exact HasDerivAt.deriv (HasDerivAt.comp (0 : ℝ) hst' ha)
  have hdy_χ : dy χ w = deriv st arg * (-2 * (w - y).im / 7) := by
    have ha_eq : (fun t : ℝ => (16 - ((w + Complex.I * (t : ℂ) - y).re ^ 2 + (w + Complex.I * (t : ℂ) - y).im ^ 2)) / 7) =
        fun t : ℝ => (16 - ((w - y).re ^ 2 + ((w - y).im + t) ^ 2)) / 7 :=
      funext fun t => by simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]; ring
    have ha : HasDerivAt (fun t : ℝ => (16 - ((w + Complex.I * (t : ℂ) - y).re ^ 2 + (w + Complex.I * (t : ℂ) - y).im ^ 2)) / 7)
        (-2 * (w - y).im / 7) 0 := by
      rw [ha_eq]
      exact (((hasDerivAt_const (0 : ℝ) 16).sub ((((hasDerivAt_id (0 : ℝ)).const_add (w - y).im).pow 2).const_add ((w - y).re ^ 2))).div_const 7).congr_deriv (by norm_num)
    have hst' : HasDerivAt st (deriv st arg) ((16 - ((w + Complex.I * ((0 : ℝ) : ℂ) - y).re ^ 2 + (w + Complex.I * ((0 : ℝ) : ℂ) - y).im ^ 2)) / 7) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]; exact (hst_cd.differentiable one_ne_zero arg).hasDerivAt
    exact HasDerivAt.deriv (HasDerivAt.comp (0 : ℝ) hst' ha)
  rw [hdx_χ, hdy_χ]
  have hd := hst_deriv_bd arg
  have hdsq : deriv st arg ^ 2 ≤ M ^ 2 := by nlinarith only [hd, hM_pos, sq_abs (deriv st arg), abs_nonneg (deriv st arg)]
  have hfac : (deriv st arg * (-2 * (w - y).re / 7)) ^ 2 + (deriv st arg * (-2 * (w - y).im / 7)) ^ 2 =
      deriv st arg ^ 2 * (4 / 49) * ((w - y).re ^ 2 + (w - y).im ^ 2) := by ring
  rw [hfac]
  have h1 : deriv st arg ^ 2 * (4 / 49) * ((w - y).re ^ 2 + (w - y).im ^ 2) ≤ M ^ 2 * (4 / 49) * 16 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hdsq (by norm_num)) hsq (by positivity) (by positivity)
  linarith [sq_nonneg M]

/-- Uniform local Caccioppoli estimate: there exists an absolute constant `C₁ > 0`
    (independent of `s, h, U, y`) such that for all `s ≥ 1` and every `y ∈ ℂ`:
    `∫_{B_3(y)} (‖covX U‖^2 + ‖covY U‖^2) ≤ C₁ * s` and
    `∫_{B_2(y)} ((dx (B - h))^2 + (dy (B - h))^2) ≤ 17 * C₁ * s`. -/
theorem localMin_caccioppoli_grad_B :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (s : ℝ), 1 ≤ s → ∀ (h : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h →
    ∀ (U : Field), okS U → localMin s h U → ∀ (y : ℂ),
      (∫ w in Metric.ball y 3, (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) ≤ C₁ * s ∧
      (∫ w in Metric.ball y 2, (dx (fun v => magB U v - h v) w ^ 2 + dy (fun v => magB U v - h v) w ^ 2)) ≤ 17 * C₁ * s := by
  let st : ℝ → ℝ := smoothStep 0 1
  have hst_cd : ContDiff ℝ 1 st := (smoothStep_contDiff zero_lt_one).of_le one_le_smTop
  obtain ⟨Mst, hMst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hst_cd.continuous_deriv le_rfl).continuousOn
  let M : ℝ := max Mst 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hst_deriv_bd : ∀ t : ℝ, |deriv st t| ≤ M := fun t => by
    by_cases h0 : t < 0
    · have hev : st =ᶠ[nhds t] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds h0) fun u hu => smoothStep_of_le (le_of_lt hu)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_pos.le
    · by_cases h1 : 1 < t
      · have hev : st =ᶠ[nhds t] fun _ => 1 :=
          Filter.eventually_of_mem (Ioi_mem_nhds h1) fun u hu => smoothStep_of_ge zero_lt_one (le_of_lt hu)
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_pos.le
      · have h := hMst t ⟨le_of_not_gt h0, le_of_not_gt h1⟩
        rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  let C₁ : ℝ := (4 * 17 * (2 * M) ^ 2 + 1) * (16 * Real.pi)
  refine ⟨C₁, by positivity, fun s hs h hh U hok hmin y => ?_⟩
  let χ : ℂ → ℝ := fun w => st ((16 - ((w - y).re ^ 2 + (w - y).im ^ 2)) / 7)
  have hχ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) χ :=
    (smoothStep_contDiff zero_lt_one).comp
      ((contDiff_const.sub (((Complex.reCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).pow 2 |>.add
        (((Complex.imCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).pow 2))).div_const 7)
  have hχ_bds : ∀ w : ℂ, 0 ≤ χ w ∧ χ w ≤ 1 := fun w => smoothStep_mem_Icc zero_lt_one _
  have hχ_one : ∀ w ∈ Metric.ball y 3, χ w = 1 := fun w hw => by
    apply smoothStep_of_ge zero_lt_one
    have hnm : ‖w - y‖ < 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hsq : (w - y).re ^ 2 + (w - y).im ^ 2 ≤ 9 := by
      have : ‖w - y‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (w - y)]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    linarith
  have hχ_supp : ∀ w : ℂ, 4 ≤ dist w y → χ w = 0 := fun w hw => by
    apply smoothStep_of_le
    have hnm : 4 ≤ ‖w - y‖ := by simpa [dist_eq_norm] using hw
    have hsq : 16 ≤ (w - y).re ^ 2 + (w - y).im ^ 2 := by
      have : 16 ≤ ‖w - y‖ ^ 2 := by nlinarith
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    linarith
  have hgradχ : ∀ w ∈ Metric.ball y 4, dx χ w ^ 2 + dy χ w ^ 2 ≤ (2 * M) ^ 2 :=
    fun w hw => caccioppoli_cutoff_grad hM_pos hst_cd hst_deriv_bd y w hw
  -- Test E-L of `U.1` with `φ w = (χ w ^ 2 : ℂ) * U.1 w` on `B_5(y)`!
  let φ : ℂ → ℂ := fun w => ((χ w ^ 2 : ℝ) : ℂ) * U.1 w
  have hφ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ :=
    ((Complex.ofRealCLM.contDiff.of_le le_top).comp (hχ_cd.pow 2)).mul hok.1
  have hφ_supp : ∀ w, 4 ≤ dist w y → φ w = 0 := fun w hw => by simp [φ, hχ_supp w hw]
  have hweak := localMin_el_scalar hh.continuous hok hmin (y := y) (t := 4) (r := 5) (by norm_num) (by norm_num) hφ_cd hφ_supp
  have hcov_φ : ∀ w : ℂ,
      covX (φ, U.2.1, U.2.2) w = ((χ w ^ 2 : ℝ) : ℂ) * covX U w + ((2 * χ w * dx χ w : ℝ) : ℂ) * U.1 w ∧
      covY (φ, U.2.1, U.2.2) w = ((χ w ^ 2 : ℝ) : ℂ) * covY U w + ((2 * χ w * dy χ w : ℝ) : ℂ) * U.1 w := fun w => by
    constructor
    · unfold covX; dsimp only [φ]
      have h1 : HasDerivAt (fun t : ℝ => (χ (w + (t : ℂ)) ^ 2 : ℝ)) (2 * χ w * dx χ w) 0 := by
        have hx1 : HasDerivAt (fun t : ℝ => χ (w + (t : ℂ))) (dx χ w) 0 := by
          have hl : HasDerivAt (fun t : ℝ => χ (w + (t : ℂ))) (fderiv ℝ χ w 1) 0 := by
            simpa only [one_mul] using hasDerivAt_line (hχ_cd.differentiable smTop_ne_zero) w (1 : ℂ)
          rwa [show dx χ w = fderiv ℝ χ w 1 from deriv_x_eq_fderiv (hχ_cd.differentiable smTop_ne_zero) w]
        exact (hx1.pow 2).congr_deriv (by simp)
      have h2 : HasDerivAt (fun t : ℝ => U.1 (w + (t : ℂ))) (deriv (fun t : ℝ => U.1 (w + (t : ℂ))) 0) 0 := by
        have hl : HasDerivAt (fun t : ℝ => U.1 (w + (t : ℂ))) (fderiv ℝ U.1 w 1) 0 := by
          simpa only [one_mul] using hasDerivAt_line (hok.1.differentiable smTop_ne_zero) w (1 : ℂ)
        rwa [deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero) w]
      have hm : HasDerivAt (fun t : ℝ => ((χ (w + (t : ℂ)) ^ 2 : ℝ) : ℂ) * U.1 (w + (t : ℂ)))
          (((2 * χ w * dx χ w : ℝ) : ℂ) * U.1 (w + ((0 : ℝ) : ℂ)) + ((χ (w + ((0 : ℝ) : ℂ)) ^ 2 : ℝ) : ℂ) * deriv (fun t : ℝ => U.1 (w + (t : ℂ))) 0) 0 :=
        h1.ofReal_comp.mul h2
      rw [hm.deriv]; simp only [Complex.ofReal_zero, add_zero]; push_cast; ring
    · unfold covY; dsimp only [φ]
      have h1 : HasDerivAt (fun t : ℝ => (χ (w + Complex.I * (t : ℂ)) ^ 2 : ℝ)) (2 * χ w * dy χ w) 0 := by
        have hy1 : HasDerivAt (fun t : ℝ => χ (w + Complex.I * (t : ℂ))) (dy χ w) 0 := by
          have hl := hasDerivAt_line (hχ_cd.differentiable smTop_ne_zero) w Complex.I
          rwa [show dy χ w = fderiv ℝ χ w Complex.I from deriv_y_eq_fderiv (hχ_cd.differentiable smTop_ne_zero) w]
        exact (hy1.pow 2).congr_deriv (by simp)
      have h2 : HasDerivAt (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) 0) 0 := by
        have hl := hasDerivAt_line (hok.1.differentiable smTop_ne_zero) w Complex.I
        rwa [deriv_y_eq_fderiv (hok.1.differentiable smTop_ne_zero) w]
      have hm : HasDerivAt (fun t : ℝ => ((χ (w + Complex.I * (t : ℂ)) ^ 2 : ℝ) : ℂ) * U.1 (w + Complex.I * (t : ℂ)))
          (((2 * χ w * dy χ w : ℝ) : ℂ) * U.1 (w + Complex.I * ((0 : ℝ) : ℂ)) + ((χ (w + Complex.I * ((0 : ℝ) : ℂ)) ^ 2 : ℝ) : ℂ) * deriv (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) 0) 0 :=
        h1.ofReal_comp.mul h2
      rw [hm.deriv]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; push_cast; ring
  have hpt : ∀ w ∈ Metric.ball y 5,
      (1 / 2 : ℝ) * (χ w ^ 2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) -
      (Metric.ball y 4).indicator (fun _ => (2 * 17 * (2 * M) ^ 2 + 1 / 8) * s) w ≤
      (starRingEnd ℂ (covX U w) * covX (φ, U.2.1, U.2.2) w).re +
      (starRingEnd ℂ (covY U w) * covY (φ, U.2.1, U.2.2) w).re +
      (s / 2) * (‖U.1 w‖ ^ 2 - 1) * (starRingEnd ℂ (U.1 w) * φ w).re := by
    intro w _
    obtain ⟨hx, hy⟩ := hcov_φ w
    rw [hx, hy]
    have h1 : ∀ (Z : ℂ) (dχ : ℝ),
        (starRingEnd ℂ Z * (((χ w ^ 2 : ℝ) : ℂ) * Z + ((2 * χ w * dχ : ℝ) : ℂ) * U.1 w)).re =
        χ w ^ 2 * ‖Z‖ ^ 2 + 2 * χ w * dχ * (starRingEnd ℂ Z * U.1 w).re := fun Z dχ => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [h1 (covX U w) (dx χ w), h1 (covY U w) (dy χ w)]
    have hpot : (starRingEnd ℂ (U.1 w) * φ w).re = χ w ^ 2 * ‖U.1 w‖ ^ 2 := by
      dsimp [φ]; rw [show starRingEnd ℂ (U.1 w) * (((χ w ^ 2 : ℝ) : ℂ) * U.1 w) =
        ((χ w ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (U.1 w) * U.1 w) by ring,
        mul_comm (starRingEnd ℂ (U.1 w)), Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hpot]
    by_cases hw4 : w ∈ Metric.ball y 4
    · rw [Set.indicator_of_mem hw4]
      have hu17 := localMin_norm_sq_le_17 hs hh.continuous hok hmin w
      have hg := hgradχ w hw4
      have hyoung : ∀ (Z : ℂ) (dχ : ℝ),
          -(2 * χ w * dχ * (starRingEnd ℂ Z * U.1 w).re) ≤ (1 / 2) * χ w ^ 2 * ‖Z‖ ^ 2 + 2 * dχ ^ 2 * ‖U.1 w‖ ^ 2 := fun Z dχ => by
        have hcs := (Complex.abs_re_le_norm (starRingEnd ℂ Z * U.1 w)).trans (by rw [norm_mul, Complex.norm_conj])
        have : 0 ≤ ((1 / Real.sqrt 2) * |χ w| * ‖Z‖ - Real.sqrt 2 * |dχ| * ‖U.1 w‖) ^ 2 := sq_nonneg _
        have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hneg : -(2 * χ w * dχ * (starRingEnd ℂ Z * U.1 w).re) ≤ 2 * |χ w| * |dχ| * (‖Z‖ * ‖U.1 w‖) := by
          calc -(2 * χ w * dχ * (starRingEnd ℂ Z * U.1 w).re) ≤ |2 * χ w * dχ * (starRingEnd ℂ Z * U.1 w).re| := neg_le_abs _
            _ = 2 * |χ w| * |dχ| * |(starRingEnd ℂ Z * U.1 w).re| := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
            _ ≤ 2 * |χ w| * |dχ| * (‖Z‖ * ‖U.1 w‖) := by gcongr
        have hsq_eq : ((1 / Real.sqrt 2) * |χ w| * ‖Z‖) ^ 2 = (1 / 2) * χ w ^ 2 * ‖Z‖ ^ 2 := by
          rw [mul_pow, mul_pow, one_div, inv_pow, hrt2, sq_abs]; ring
        have hsq_eq2 : (Real.sqrt 2 * |dχ| * ‖U.1 w‖) ^ 2 = 2 * dχ ^ 2 * ‖U.1 w‖ ^ 2 := by
          rw [mul_pow, mul_pow, hrt2, sq_abs]
        have hmid : 2 * ((1 / Real.sqrt 2) * |χ w| * ‖Z‖) * (Real.sqrt 2 * |dχ| * ‖U.1 w‖) =
            2 * |χ w| * |dχ| * (‖Z‖ * ‖U.1 w‖) := by
          have : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [this]
        nlinarith
      have hpot_lb : -(1 / 8) * s ≤ (s / 2) * (‖U.1 w‖ ^ 2 - 1) * (χ w ^ 2 * ‖U.1 w‖ ^ 2) := by
        have h01 := hχ_bds w
        have hχ2 : 0 ≤ χ w ^ 2 ∧ χ w ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith only [h01.1, h01.2]⟩
        have hquad : -(1 / 4 : ℝ) ≤ (‖U.1 w‖ ^ 2 - 1) * ‖U.1 w‖ ^ 2 := by nlinarith only [sq_nonneg (‖U.1 w‖ ^ 2 - 1 / 2)]
        have hs_q : -(1 / 4 : ℝ) * χ w ^ 2 ≤ (‖U.1 w‖ ^ 2 - 1) * ‖U.1 w‖ ^ 2 * χ w ^ 2 := mul_le_mul_of_nonneg_right hquad hχ2.1
        nlinarith only [hs_q, hχ2.2, hs]
      have hgrad_bd : 2 * (dx χ w ^ 2 + dy χ w ^ 2) * ‖U.1 w‖ ^ 2 ≤ 2 * 17 * (2 * M) ^ 2 * s := by
        nlinarith only [hg, hu17, hs, sq_nonneg (dx χ w), sq_nonneg (dy χ w), sq_nonneg ‖U.1 w‖, sq_nonneg (2 * M)]
      linarith [hyoung (covX U w) (dx χ w), hyoung (covY U w) (dy χ w)]
    · rw [Set.indicator_of_notMem hw4, sub_zero]
      have h4 : 4 ≤ dist w y := by simpa [Metric.mem_ball, not_lt] using hw4
      rw [hχ_supp w h4]; simp
  have hc_rhs : Continuous (fun w => (starRingEnd ℂ (covX U w) * covX (φ, U.2.1, U.2.2) w).re +
      (starRingEnd ℂ (covY U w) * covY (φ, U.2.1, U.2.2) w).re +
      (s / 2) * (‖U.1 w‖ ^ 2 - 1) * (starRingEnd ℂ (U.1 w) * φ w).re) :=
    ((Complex.continuous_re.comp ((Complex.continuous_conj.comp (covX_cont hok)).mul (covX_cont (U := (φ, U.2.1, U.2.2)) ⟨hφ_cd, hok.2.1, hok.2.2⟩))).add
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp (covY_cont hok)).mul (covY_cont (U := (φ, U.2.1, U.2.2)) ⟨hφ_cd, hok.2.1, hok.2.2⟩)))).add
      ((continuous_const.mul ((hok.1.continuous.norm.pow 2).sub continuous_const)).mul
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp hok.1.continuous).mul hφ_cd.continuous)))
  have hc_kin : Continuous (fun w => χ w ^ 2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) :=
    (hχ_cd.continuous.pow 2).mul (((covX_cont hok).norm.pow 2).add ((covY_cont hok).norm.pow 2))
  have hi_ind : IntegrableOn ((Metric.ball y 4).indicator (fun _ => (2 * 17 * (2 * M) ^ 2 + 1 / 8) * s)) (Metric.ball y 5) :=
    (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)).integrable_indicator measurableSet_ball |>.integrableOn
  have hmono := setIntegral_mono_on ((int_on_ball hc_kin y 5 |>.const_mul (1 / 2)).sub hi_ind)
    (int_on_ball hc_rhs y 5) measurableSet_ball hpt
  have isub := integral_sub (μ := volume.restrict (Metric.ball y 5))
    (f := fun w => 1 / 2 * (χ w ^ 2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)))
    (g := (Metric.ball y 4).indicator (fun _ => (2 * 17 * (2 * M) ^ 2 + 1 / 8) * s))
    (int_on_ball (f := fun w => 1 / 2 * (χ w ^ 2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2))) (hc_kin.const_mul (1 / 2)) y 5) hi_ind
  dsimp only [Pi.sub_apply] at hmono
  rw [isub, integral_const_mul, hweak] at hmono
  have hind_val : (∫ w in Metric.ball y 5, (Metric.ball y 4).indicator (fun _ => (2 * 17 * (2 * M) ^ 2 + 1 / 8) * s) w) =
      (2 * 17 * (2 * M) ^ 2 + 1 / 8) * s * (16 * Real.pi) := by
    rw [setIntegral_indicator measurableSet_ball,
      Set.inter_eq_self_of_subset_right (Metric.ball_subset_ball (by norm_num : (4 : ℝ) ≤ 5)),
      setIntegral_const, smul_eq_mul, mul_comm]
    have hvol : volume.real (Metric.ball y 4) = 16 * Real.pi := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    rw [hvol]
  rw [hind_val] at hmono
  have hkin_b3 : (∫ w in Metric.ball y 3, (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) ≤ C₁ * s := by
    have h1 : (∫ w in Metric.ball y 3, (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) =
        ∫ w in Metric.ball y 3, χ w ^ 2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) :=
      setIntegral_congr_fun measurableSet_ball fun w hw => by rw [hχ_one w hw, one_pow, one_mul]
    have h2 : (∫ w in Metric.ball y 3, χ w ^ 2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) ≤
        ∫ w in Metric.ball y 5, χ w ^ 2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) :=
      setIntegral_mono_set (int_on_ball hc_kin y 5)
        (ae_of_all _ fun w => mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (Eventually.of_forall (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 5)))
    have htot : (∫ w in Metric.ball y 5, χ w ^ 2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) ≤ C₁ * s := by
      dsimp [C₁]
      nlinarith only [hmono, Real.pi_pos, hs]
    exact (h1.trans_le h2).trans htot
  refine ⟨hkin_b3, ?_⟩
  have hgrad_le : ∀ w ∈ Metric.ball y 2,
      dx (fun v => magB U v - h v) w ^ 2 + dy (fun v => magB U v - h v) w ^ 2 ≤
      17 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) := fun w hw => by
    obtain ⟨hdxB, hdyB⟩ := localMin_el_gauge hh hok hmin y two_pos w hw
    rw [hdxB, hdyB]
    have h1 : (-(starRingEnd ℂ (U.1 w) * covY U w).im) ^ 2 ≤ ‖U.1 w‖ ^ 2 * ‖covY U w‖ ^ 2 := by
      have hcs := (Complex.abs_im_le_norm (starRingEnd ℂ (U.1 w) * covY U w)).trans (by rw [norm_mul, Complex.norm_conj])
      calc (-(starRingEnd ℂ (U.1 w) * covY U w).im) ^ 2
          = |(starRingEnd ℂ (U.1 w) * covY U w).im| ^ 2 := by rw [neg_sq, sq_abs]
        _ ≤ (‖U.1 w‖ * ‖covY U w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖U.1 w‖ ^ 2 * ‖covY U w‖ ^ 2 := by ring
    have h2 : ((starRingEnd ℂ (U.1 w) * covX U w).im) ^ 2 ≤ ‖U.1 w‖ ^ 2 * ‖covX U w‖ ^ 2 := by
      have hcs := (Complex.abs_im_le_norm (starRingEnd ℂ (U.1 w) * covX U w)).trans (by rw [norm_mul, Complex.norm_conj])
      calc ((starRingEnd ℂ (U.1 w) * covX U w).im) ^ 2
          = |(starRingEnd ℂ (U.1 w) * covX U w).im| ^ 2 := (sq_abs _).symm
        _ ≤ (‖U.1 w‖ * ‖covX U w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖U.1 w‖ ^ 2 * ‖covX U w‖ ^ 2 := by ring
    nlinarith only [h1, h2, localMin_norm_sq_le_17 hs hh.continuous hok hmin w, sq_nonneg ‖covX U w‖, sq_nonneg ‖covY U w‖]
  have hBh_cd : ContDiff ℝ 2 (fun v => magB U v - h v) := by
    have hBx : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (dx U.2.2) := by
      have : dx U.2.2 = fun w => fderiv ℝ U.2.2 w 1 := funext (deriv_x_eq_fderiv (hok.2.2.differentiable smTop_ne_zero))
      rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp (hok.2.2.fderiv_right smTop_add_one_le)
    have hBy : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (dy U.2.1) := by
      have : dy U.2.1 = fun w => fderiv ℝ U.2.1 w Complex.I := funext (deriv_y_eq_fderiv (hok.2.1.differentiable smTop_ne_zero))
      rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp (hok.2.1.fderiv_right smTop_add_one_le)
    exact ((hBx.sub hBy).sub hh).of_le two_le_smTop
  have h1 := setIntegral_mono_on (int_on_ball (((continuous_dx2 hBh_cd).pow 2).add ((continuous_dy2 hBh_cd).pow 2)) y 2)
    (int_on_ball (((covX_cont hok).norm.pow 2).add ((covY_cont hok).norm.pow 2) |>.const_mul 17) y 2)
    measurableSet_ball hgrad_le
  rw [integral_const_mul] at h1
  have h2 := setIntegral_mono_set
    (int_on_ball (((covX_cont hok).norm.pow 2).add ((covY_cont hok).norm.pow 2)) y 3)
    (ae_of_all _ fun w => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Eventually.of_forall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)))
  have h1' : (∫ w in Metric.ball y 2, (dx (fun v => magB U v - h v) w ^ 2 + dy (fun v => magB U v - h v) w ^ 2)) ≤
      17 * (∫ w in Metric.ball y 2, (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) := h1
  have h2' : (∫ w in Metric.ball y 2, (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) ≤
      (∫ w in Metric.ball y 3, (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2)) := h2
  linarith [h1', h2', hkin_b3]

/-- Elementary 2D Poincaré inequality on any disc `B_r(y)` for `C^1` functions! -/
theorem poincare_ball {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (y : ℂ) {r : ℝ} (hr : 0 < r) :
    let μ := (∫ z in Metric.ball y r, f z) / (Real.pi * r ^ 2)
    (∫ z in Metric.ball y r, (f z - μ) ^ 2) ≤
      8 * r ^ 2 * (∫ z in Metric.ball y r, (dx f z ^ 2 + dy f z ^ 2)) := by
  intro μ
  have hfd_c : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hdx_eq : ∀ z, dx f z = fderiv ℝ f z 1 := deriv_x_eq_fderiv (hf.differentiable one_ne_zero)
  have hdy_eq : ∀ z, dy f z = fderiv ℝ f z Complex.I := deriv_y_eq_fderiv (hf.differentiable one_ne_zero)
  have hdx_c : Continuous (dx f) := by
    rw [funext hdx_eq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp hfd_c
  have hdy_c : Continuous (dy f) := by
    rw [funext hdy_eq]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp hfd_c
  let g : ℂ → ℝ := fun z => dx f z ^ 2 + dy f z ^ 2
  have hg_c : Continuous g := (hdx_c.pow 2).add (hdy_c.pow 2)
  have hvol : volume.real (Metric.ball y r) = Real.pi * r ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have hvol_pos : 0 < Real.pi * r ^ 2 := by positivity
  -- Pointwise FTC + Cauchy-Schwarz: `(f z - f w)^2 ≤ 4 r^2 ∫_0^1 g (w + t (z - w)) dt`!
  have hpt : ∀ z ∈ Metric.ball y r, ∀ w ∈ Metric.ball y r,
      (f z - f w) ^ 2 ≤ 4 * r ^ 2 * ∫ t in (0 : ℝ)..1, g (w + (t : ℂ) * (z - w)) := by
    intro z hz w hw
    have hftc : f z - f w = ∫ t in (0 : ℝ)..1,
        ((z - w).re * dx f (w + (t : ℂ) * (z - w)) + (z - w).im * dy f (w + (t : ℂ) * (z - w))) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => f (w + (s : ℂ) * (z - w)))
            ((z - w).re * dx f (w + (t : ℂ) * (z - w)) + (z - w).im * dy f (w + (t : ℂ) * (z - w))) t := fun t _ => by
        have hl : HasDerivAt (fun s : ℝ => w + (s : ℂ) * (z - w)) (z - w) t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (z - w)).const_add w
        have hf1 := ((hf.differentiable one_ne_zero) (w + (t : ℂ) * (z - w))).hasFDerivAt.comp_hasDerivAt t hl
        refine hf1.congr_deriv ?_
        have hde : z - w = (z - w).re • (1 : ℂ) + (z - w).im • Complex.I := by apply Complex.ext <;> simp
        calc (fderiv ℝ f (w + (t : ℂ) * (z - w))) (z - w)
            = (fderiv ℝ f (w + (t : ℂ) * (z - w))) ((z - w).re • (1 : ℂ) + (z - w).im • Complex.I) := by rw [← hde]
          _ = (z - w).re * dx f (w + (t : ℂ) * (z - w)) + (z - w).im * dy f (w + (t : ℂ) * (z - w)) := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hdx_eq, ← hdy_eq]
      have hc : Continuous (fun t : ℝ => (z - w).re * dx f (w + (t : ℂ) * (z - w)) + (z - w).im * dy f (w + (t : ℂ) * (z - w))) :=
        (continuous_const.mul (hdx_c.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).add
          (continuous_const.mul (hdy_c.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)).symm
    have hnorm_zw : ‖z - w‖ ≤ 2 * r := by
      have h1 : ‖z - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 : ‖w - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have : z - w = (z - y) - (w - y) := by ring
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    let hφ : ℝ → ℝ := fun t => (z - w).re * dx f (w + (t : ℂ) * (z - w)) + (z - w).im * dy f (w + (t : ℂ) * (z - w))
    have hφ_c : Continuous hφ :=
      (continuous_const.mul (hdx_c.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).add
        (continuous_const.mul (hdy_c.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
    have hcs_pt : ∀ t : ℝ, hφ t ^ 2 ≤ 4 * r ^ 2 * g (w + (t : ℂ) * (z - w)) := fun t => by
      dsimp [hφ, g]
      have h1 : ((z - w).re * dx f (w + (t : ℂ) * (z - w)) + (z - w).im * dy f (w + (t : ℂ) * (z - w))) ^ 2 ≤
          ((z - w).re ^ 2 + (z - w).im ^ 2) * (dx f (w + (t : ℂ) * (z - w)) ^ 2 + dy f (w + (t : ℂ) * (z - w)) ^ 2) := by
        nlinarith [sq_nonneg ((z - w).re * dy f (w + (t : ℂ) * (z - w)) - (z - w).im * dx f (w + (t : ℂ) * (z - w)))]
      have h2 : (z - w).re ^ 2 + (z - w).im ^ 2 ≤ 4 * r ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith [norm_nonneg (z - w)]
      simp only [Complex.sub_re, Complex.sub_im] at h1 h2
      nlinarith only [h1, h2, sq_nonneg (dx f (w + (t : ℂ) * (z - w))), sq_nonneg (dy f (w + (t : ℂ) * (z - w)))]
    have hjensen : (∫ t in (0 : ℝ)..1, hφ t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, hφ t ^ 2 := by
      set I := ∫ t in (0 : ℝ)..1, hφ t
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (hφ t - I) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
      have heq : (fun t : ℝ => (hφ t - I) ^ 2) = fun t => hφ t ^ 2 - 2 * I * hφ t + I ^ 2 := funext fun t => by ring
      have ia := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := fun t => hφ t ^ 2 - 2 * I * hφ t) (g := fun _ => I ^ 2)
        (((hφ_c.pow 2).sub (continuous_const.mul hφ_c)).intervalIntegrable (μ := volume) 0 1)
        (intervalIntegrable_const (μ := volume))
      have isub := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := fun t => hφ t ^ 2) (g := fun t => 2 * I * hφ t)
        ((hφ_c.pow 2).intervalIntegrable (μ := volume) 0 1)
        ((continuous_const.mul hφ_c).intervalIntegrable (μ := volume) 0 1)
      rw [heq, ia, isub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hnn
      change 0 ≤ (∫ t in (0 : ℝ)..1, hφ t ^ 2) - 2 * I * I + I ^ 2 at hnn
      linarith [hnn, sq I]
    rw [hftc]
    calc (∫ t in (0 : ℝ)..1, hφ t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, hφ t ^ 2 := hjensen
      _ ≤ ∫ t in (0 : ℝ)..1, 4 * r ^ 2 * g (w + (t : ℂ) * (z - w)) :=
          intervalIntegral.integral_mono_on zero_le_one ((hφ_c.pow 2).intervalIntegrable 0 1)
            ((continuous_const.mul (hg_c.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable 0 1)
            fun t _ => hcs_pt t
      _ = 4 * r ^ 2 * ∫ t in (0 : ℝ)..1, g (w + (t : ℂ) * (z - w)) := intervalIntegral.integral_const_mul _ _
  -- Scaling bound on `B_r(y)`: for `a > 0`, `z₀ ∈ ℂ`, `∫_{w ∈ B_r(y)} g (z₀ + a * w) ≤ a⁻² * ∫_{u ∈ B_r(y)} g u` whenever `z₀ + a • B_r(y) ⊆ B_r(y)`!
  have hscale : ∀ (a : ℝ), 0 < a → ∀ (z₀ : ℂ), (∀ w ∈ Metric.ball y r, z₀ + (a : ℂ) * w ∈ Metric.ball y r) →
      (∫ w in Metric.ball y r, g (z₀ + (a : ℂ) * w)) ≤ a⁻¹ ^ 2 * ∫ u in Metric.ball y r, g u := by
    intro a ha z₀ hsub
    have hpre : (fun w : ℂ => z₀ + (a : ℂ) * w) '' Metric.ball y r ⊆ Metric.ball y r := by
      rintro u ⟨w, hw, rfl⟩; exact hsub w hw
    have himg_eq : (fun w : ℂ => z₀ + (a : ℂ) * w) '' Metric.ball y r = Metric.ball (z₀ + (a : ℂ) * y) (a * r) := by
      ext u; constructor
      · rintro ⟨w, hw, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        rw [show z₀ + (a : ℂ) * w - (z₀ + (a : ℂ) * y) = (a : ℂ) * (w - y) by ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
        exact mul_lt_mul_of_pos_left hw ha
      · intro hu
        refine ⟨y + ((a⁻¹ : ℝ) : ℂ) * (u - (z₀ + (a : ℂ) * y)), ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
          have := mul_lt_mul_of_pos_left hu (inv_pos.mpr ha)
          rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
        · have hne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
          rw [Complex.ofReal_inv]; field_simp [hne]; ring
    have h1 : (∫ w in Metric.ball y r, g (z₀ + (a : ℂ) * w)) =
        (a : ℝ)⁻¹ ^ 2 * ∫ u in (fun w : ℂ => z₀ + (a : ℂ) * w) '' Metric.ball y r, g u := by
      rw [himg_eq, ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      simp_rw [show ∀ w : ℂ, (a : ℂ) * w = a • w from fun w => by simp [Complex.real_smul]]
      have hadd := MeasureTheory.integral_add_left_eq_self (μ := volume) (fun u => (Metric.ball (z₀ + (a : ℂ) * y) (a * r)).indicator g u) z₀
      rw [show (∫ w : ℂ, (Metric.ball y r).indicator (fun w => g (z₀ + a • w)) w) =
          ∫ w : ℂ, ((fun u : ℂ => a • u) '' Metric.ball y r).indicator (fun v => g (z₀ + v)) (a • w) by
        congr 1; funext w
        by_cases hw : w ∈ Metric.ball y r
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (s := (fun u : ℂ => a • u) '' Metric.ball y r) ⟨w, hw, rfl⟩]
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (by
            rintro ⟨w', hw', heq⟩; exact hw ((smul_right_injective ℂ ha.ne' heq) ▸ hw'))]]
      rw [Measure.integral_comp_smul volume (fun v => ((fun u : ℂ => a • u) '' Metric.ball y r).indicator (fun v => g (z₀ + v)) v) a]
      rw [show |(a ^ Module.finrank ℝ ℂ)⁻¹| = a⁻¹ ^ 2 by simp [abs_of_pos ha, inv_pow], smul_eq_mul]
      congr 1
      have hball_eq : Metric.ball (z₀ + a • y) (a * r) = Metric.ball (z₀ + (a : ℂ) * y) (a * r) := by
        simp [Complex.real_smul]
      rw [hball_eq, ← hadd]
      congr 1; funext v
      by_cases hv : v ∈ (fun u : ℂ => a • u) '' Metric.ball y r
      · rcases hv with ⟨w, hw, rfl⟩
        have hm : z₀ + a • w ∈ Metric.ball (z₀ + (a : ℂ) * y) (a * r) := by
          rw [← himg_eq]; exact ⟨w, hw, by simp [Complex.real_smul]⟩
        rw [Set.indicator_of_mem (s := (fun u : ℂ => a • u) '' Metric.ball y r) ⟨w, hw, rfl⟩, Set.indicator_of_mem hm]
      · have hnm : z₀ + v ∉ Metric.ball (z₀ + (a : ℂ) * y) (a * r) := by
          rw [← himg_eq]; rintro ⟨w, hw, heq⟩; exact hv ⟨w, hw, by simpa [Complex.real_smul] using add_left_cancel heq⟩
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hnm]
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (int_on_ball hg_c y r) (ae_of_all _ fun u => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Eventually.of_forall hpre))
      (sq_nonneg _)
  -- Integrate `hpt` over `(z, w) ∈ B_r(y) × B_r(y)`!
  have hLHS : (∫ z in Metric.ball y r, ∫ w in Metric.ball y r, (f z - f w) ^ 2) =
      2 * (Real.pi * r ^ 2) * ∫ z in Metric.ball y r, (f z - μ) ^ 2 := by
    have hmean : (∫ z in Metric.ball y r, (f z - μ)) = 0 := by
      rw [integral_sub (int_on_ball hf.continuous y r) (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)),
        setIntegral_const, smul_eq_mul, hvol]
      dsimp [μ]; field_simp [hvol_pos.ne']; ring
    have hinner : ∀ z : ℂ, (∫ w in Metric.ball y r, (f z - f w) ^ 2) =
        (Real.pi * r ^ 2) * (f z - μ) ^ 2 + ∫ w in Metric.ball y r, (f w - μ) ^ 2 := fun z => by
      have hexp : (fun w : ℂ => (f z - f w) ^ 2) = fun w => (f z - μ) ^ 2 - 2 * (f z - μ) * (f w - μ) + (f w - μ) ^ 2 :=
        funext fun w => by ring
      have hc_sub : Continuous (fun w : ℂ => (f z - μ) ^ 2 - 2 * (f z - μ) * (f w - μ)) :=
        continuous_const.sub (continuous_const.mul (hf.continuous.sub continuous_const))
      have i1 := integral_add (μ := volume.restrict (Metric.ball y r))
        (f := fun w => (f z - μ) ^ 2 - 2 * (f z - μ) * (f w - μ)) (g := fun w => (f w - μ) ^ 2)
        (int_on_ball (f := fun w => (f z - μ) ^ 2 - 2 * (f z - μ) * (f w - μ)) hc_sub y r)
        (int_on_ball (f := fun w => (f w - μ) ^ 2) ((hf.continuous.sub continuous_const).pow 2) y r)
      have i2 := integral_sub (μ := volume.restrict (Metric.ball y r))
        (f := fun _ => (f z - μ) ^ 2) (g := fun w => 2 * (f z - μ) * (f w - μ))
        (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
        (int_on_ball (f := fun w => 2 * (f z - μ) * (f w - μ)) (continuous_const.mul (hf.continuous.sub continuous_const)) y r)
      rw [hexp, i1, i2, integral_const_mul, hmean, mul_zero, sub_zero, setIntegral_const, smul_eq_mul, hvol]
    simp_rw [hinner]
    have hi_c : IntegrableOn (fun _ : ℂ => ∫ w in Metric.ball y r, (f w - μ) ^ 2) (Metric.ball y r) :=
      integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)
    have i3 := integral_add (μ := volume.restrict (Metric.ball y r))
      (f := fun z => (Real.pi * r ^ 2) * (f z - μ) ^ 2) (g := fun _ => ∫ w in Metric.ball y r, (f w - μ) ^ 2)
      (int_on_ball (f := fun z => (Real.pi * r ^ 2) * (f z - μ) ^ 2) (continuous_const.mul ((hf.continuous.sub continuous_const).pow 2)) y r)
      hi_c
    rw [i3, integral_const_mul, setIntegral_const, smul_eq_mul, hvol]
    ring
  have hG_bound : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ z ∈ Metric.closedBall y r, ∀ w ∈ Metric.closedBall y r, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖g (w + (t : ℂ) * (z - w))‖ ≤ M_g := by
    obtain ⟨M_g, hM_g⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hg_c.continuousOn
    refine ⟨max M_g 0, le_max_right _ _, fun z hz w hw t ht => ?_⟩
    have hconv : w + (t : ℂ) * (z - w) ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz hw ⊢
      have : w + (t : ℂ) * (z - w) - y = ((1 - t : ℝ) : ℂ) * (w - y) + (t : ℂ) * (z - y) := by push_cast; ring
      rw [this]; exact (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
        nlinarith only [ht.1, ht.2, hz, hw])
    exact (hM_g _ hconv).trans (le_max_left _ _)
  obtain ⟨M_g, hMg_nn, hMg⟩ := hG_bound
  have hfinB : IsFiniteMeasure (volume.restrict (Metric.ball y r)) :=
    ⟨by rw [Measure.restrict_apply_univ, Complex.volume_ball]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top⟩
  have hfinI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let μB := volume.restrict (Metric.ball y r)
  let μI := volume.restrict (Ioc (0 : ℝ) 1)
  have hae_B : ∀ᵐ q : ℂ × ℂ ∂(μB.prod μB), q.1 ∈ Metric.ball y r ∧ q.2 ∈ Metric.ball y r := by
    change ∀ᵐ q : ℂ × ℂ ∂((volume.restrict (Metric.ball y r)).prod (volume.restrict (Metric.ball y r))), q ∈ Metric.ball y r ×ˢ Metric.ball y r
    rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
  have hae_BI : ∀ᵐ p : (ℂ × ℂ) × ℝ ∂((μB.prod μB).prod μI), (p.1.1 ∈ Metric.ball y r ∧ p.1.2 ∈ Metric.ball y r) ∧ p.2 ∈ Ioc (0 : ℝ) 1 := by
    change ∀ᵐ p : (ℂ × ℂ) × ℝ ∂(((volume.restrict (Metric.ball y r)).prod (volume.restrict (Metric.ball y r))).prod (volume.restrict (Ioc (0 : ℝ) 1))),
      p ∈ (Metric.ball y r ×ˢ Metric.ball y r) ×ˢ Ioc (0 : ℝ) 1
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact ae_restrict_mem ((measurableSet_ball.prod measurableSet_ball).prod measurableSet_Ioc)
  have hG_int_t : ∀ t ∈ Ioc (0 : ℝ) 1,
      Integrable (fun p : ℂ × ℂ => g (p.2 + (t : ℂ) * (p.1 - p.2))) (μB.prod μB) := fun t ht =>
    (integrable_const M_g).mono'
      (hg_c.comp (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
      (hae_B.mono fun p ⟨hz, hw⟩ =>
        hMg p.1 (Metric.ball_subset_closedBall hz) p.2 (Metric.ball_subset_closedBall hw) t (Ioc_subset_Icc_self ht))
  have hG_int : Integrable (fun p : (ℂ × ℂ) × ℝ => g (p.1.2 + (p.2 : ℂ) * (p.1.1 - p.1.2))) ((μB.prod μB).prod μI) := by
    have hcont : Continuous (fun p : (ℂ × ℂ) × ℝ => g (p.1.2 + (p.2 : ℂ) * (p.1.1 - p.1.2))) :=
      hg_c.comp (continuous_snd.comp continuous_fst |>.add
        ((Complex.continuous_ofReal.comp continuous_snd).mul
          ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))))
    refine (integrable_const M_g).mono' hcont.aestronglyMeasurable ?_
    exact hae_BI.mono fun p ⟨⟨hz, hw⟩, ht⟩ =>
      hMg p.1.1 (Metric.ball_subset_closedBall hz) p.1.2 (Metric.ball_subset_closedBall hw) p.2 (Ioc_subset_Icc_self ht)
  have hRHS : (∫ z in Metric.ball y r, ∫ w in Metric.ball y r, ∫ t in (0 : ℝ)..1, g (w + (t : ℂ) * (z - w))) ≤
      4 * (Real.pi * r ^ 2) * ∫ u in Metric.ball y r, g u := by
    have hswap : (∫ z in Metric.ball y r, ∫ w in Metric.ball y r, ∫ t in (0 : ℝ)..1, g (w + (t : ℂ) * (z - w))) =
        ∫ t in Ioc (0 : ℝ) 1, ∫ z in Metric.ball y r, ∫ w in Metric.ball y r, g (w + (t : ℂ) * (z - w)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      calc (∫ z, ∫ w, ∫ t, g (w + (t : ℂ) * (z - w)) ∂μI ∂μB ∂μB)
          = ∫ q : ℂ × ℂ, (∫ t, g (q.2 + (t : ℂ) * (q.1 - q.2)) ∂μI) ∂(μB.prod μB) :=
              (integral_prod _ hG_int.integral_prod_left).symm
        _ = ∫ t, (∫ q : ℂ × ℂ, g (q.2 + (t : ℂ) * (q.1 - q.2)) ∂(μB.prod μB)) ∂μI :=
              integral_integral_swap hG_int
        _ = ∫ t, ∫ z, ∫ w, g (w + (t : ℂ) * (z - w)) ∂μB ∂μB ∂μI :=
              setIntegral_congr_fun measurableSet_Ioc fun t ht => integral_prod _ (hG_int_t t ht)
    rw [hswap]
    have ht_bd : ∀ t ∈ Ioc (0 : ℝ) 1,
        (∫ z in Metric.ball y r, ∫ w in Metric.ball y r, g (w + (t : ℂ) * (z - w))) ≤
        4 * (Real.pi * r ^ 2) * ∫ u in Metric.ball y r, g u := fun t ht => by
      by_cases hhalf : t ≤ 1 / 2
      · have h1 : ∀ z ∈ Metric.ball y r,
            (∫ w in Metric.ball y r, g (w + (t : ℂ) * (z - w))) ≤ 4 * ∫ u in Metric.ball y r, g u := fun z hz => by
          have heq : (fun w : ℂ => g (w + (t : ℂ) * (z - w))) = fun w => g ((t : ℂ) * z + ((1 - t : ℝ) : ℂ) * w) :=
            funext fun w => by congr 1; push_cast; ring
          rw [heq]
          have hs := hscale (1 - t) (by linarith) ((t : ℂ) * z) fun w hw => by
            rw [Metric.mem_ball, dist_eq_norm] at hz hw ⊢
            have : (t : ℂ) * z + ((1 - t : ℝ) : ℂ) * w - y = (t : ℂ) * (z - y) + ((1 - t : ℝ) : ℂ) * (w - y) := by push_cast; ring
            rw [this]; exact (norm_add_le _ _).trans_lt (by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg (by linarith)]
              nlinarith only [ht.1, hhalf, hz, hw])
          have hinv : (1 - t)⁻¹ ^ 2 ≤ 4 := by
            have : (1 / 2 : ℝ) ≤ 1 - t := by linarith
            have : (1 - t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
            nlinarith [inv_nonneg.mpr (show 0 ≤ 1 - t by linarith)]
          exact hs.trans (mul_le_mul_of_nonneg_right hinv (integral_nonneg fun u => add_nonneg (sq_nonneg _) (sq_nonneg _)))
        calc (∫ z in Metric.ball y r, ∫ w in Metric.ball y r, g (w + (t : ℂ) * (z - w)))
            ≤ ∫ _z in Metric.ball y r, (4 * ∫ u in Metric.ball y r, g u) :=
                setIntegral_mono_on (hG_int_t t ht).integral_prod_left
                  (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
                  measurableSet_ball h1
          _ = 4 * (Real.pi * r ^ 2) * ∫ u in Metric.ball y r, g u := by
                rw [setIntegral_const, smul_eq_mul, hvol]; ring
      · push Not at hhalf
        have h1 : ∀ w ∈ Metric.ball y r,
            (∫ z in Metric.ball y r, g (w + (t : ℂ) * (z - w))) ≤ 4 * ∫ u in Metric.ball y r, g u := fun w hw => by
          have heq : (fun z : ℂ => g (w + (t : ℂ) * (z - w))) = fun z => g (((1 - t : ℝ) : ℂ) * w + (t : ℂ) * z) :=
            funext fun z => by congr 1; push_cast; ring
          rw [heq]
          have hs := hscale t ht.1 (((1 - t : ℝ) : ℂ) * w) fun z hz => by
            rw [Metric.mem_ball, dist_eq_norm] at hw hz ⊢
            have : ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * z - y = ((1 - t : ℝ) : ℂ) * (w - y) + (t : ℂ) * (z - y) := by push_cast; ring
            rw [this]; exact (norm_add_le _ _).trans_lt (by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1.le]
              nlinarith only [ht.1, ht.2, hhalf, hz, hw])
          have hinv : t⁻¹ ^ 2 ≤ 4 := by
            have : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht.1 two_pos]; linarith
            nlinarith [inv_nonneg.mpr ht.1.le]
          exact hs.trans (mul_le_mul_of_nonneg_right hinv (integral_nonneg fun u => add_nonneg (sq_nonneg _) (sq_nonneg _)))
        rw [integral_integral_swap (hG_int_t t ht)]
        calc (∫ w in Metric.ball y r, ∫ z in Metric.ball y r, g (w + (t : ℂ) * (z - w)))
            ≤ ∫ _w in Metric.ball y r, (4 * ∫ u in Metric.ball y r, g u) :=
                setIntegral_mono_on (hG_int_t t ht).integral_prod_right
                  (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
                  measurableSet_ball h1
          _ = 4 * (Real.pi * r ^ 2) * ∫ u in Metric.ball y r, g u := by
                rw [setIntegral_const, smul_eq_mul, hvol]; ring
    have houter_int : Integrable (fun t : ℝ => ∫ z in Metric.ball y r, ∫ w in Metric.ball y r, g (w + (t : ℂ) * (z - w))) μI :=
      hG_int.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => integral_prod _ (hG_int_t t ht))
    calc (∫ t in Ioc (0 : ℝ) 1, ∫ z in Metric.ball y r, ∫ w in Metric.ball y r, g (w + (t : ℂ) * (z - w)))
        ≤ ∫ _t in Ioc (0 : ℝ) 1, (4 * (Real.pi * r ^ 2) * ∫ u in Metric.ball y r, g u) :=
            setIntegral_mono_on houter_int
              (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc ht_bd
      _ = 4 * (Real.pi * r ^ 2) * ∫ u in Metric.ball y r, g u := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
  have hF_int : Integrable (fun q : ℂ × ℂ => ∫ t in (0 : ℝ)..1, g (q.2 + (t : ℂ) * (q.1 - q.2))) (μB.prod μB) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hG_int.integral_prod_left
  have hLHS_int : Integrable (fun q : ℂ × ℂ => (f q.1 - f q.2) ^ 2) (μB.prod μB) := by
    obtain ⟨Mf, hMf⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn hf.continuous.continuousOn
    refine (integrable_const ((2 * max Mf 0) ^ 2)).mono'
      (((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)).pow 2).aestronglyMeasurable ?_
    refine hae_B.mono fun q hq => ?_
    have hz : q.1 ∈ Metric.ball y r := hq.1
    have hw : q.2 ∈ Metric.ball y r := hq.2
    have h1 : |f q.1| ≤ max Mf 0 := by
      have hm := hMf q.1 (Metric.ball_subset_closedBall hz)
      rw [Real.norm_eq_abs] at hm; exact hm.trans (le_max_left _ _)
    have h2 : |f q.2| ≤ max Mf 0 := by
      have hm := hMf q.2 (Metric.ball_subset_closedBall hw)
      rw [Real.norm_eq_abs] at hm; exact hm.trans (le_max_left _ _)
    have habs : |f q.1 - f q.2| ≤ 2 * max Mf 0 := by
      linarith [(abs_sub (f q.1) (f q.2)).trans (add_le_add h1 h2)]
    rw [Real.norm_of_nonneg (sq_nonneg (f q.1 - f q.2)), ← sq_abs (f q.1 - f q.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hmain : (∫ z in Metric.ball y r, ∫ w in Metric.ball y r, (f z - f w) ^ 2) ≤
      4 * r ^ 2 * ∫ z in Metric.ball y r, ∫ w in Metric.ball y r, ∫ t in (0 : ℝ)..1, g (w + (t : ℂ) * (z - w)) := by
    calc (∫ z in Metric.ball y r, ∫ w in Metric.ball y r, (f z - f w) ^ 2)
        = ∫ q : ℂ × ℂ, (f q.1 - f q.2) ^ 2 ∂(μB.prod μB) := (integral_prod _ hLHS_int).symm
      _ ≤ ∫ q : ℂ × ℂ, (4 * r ^ 2 * ∫ t in (0 : ℝ)..1, g (q.2 + (t : ℂ) * (q.1 - q.2))) ∂(μB.prod μB) :=
            integral_mono_ae hLHS_int (hF_int.const_mul (4 * r ^ 2))
              (hae_B.mono fun q ⟨hz, hw⟩ => hpt q.1 hz q.2 hw)
      _ = 4 * r ^ 2 * ∫ q : ℂ × ℂ, (∫ t in (0 : ℝ)..1, g (q.2 + (t : ℂ) * (q.1 - q.2))) ∂(μB.prod μB) :=
            integral_const_mul _ _
      _ = 4 * r ^ 2 * ∫ z in Metric.ball y r, ∫ w in Metric.ball y r, ∫ t in (0 : ℝ)..1, g (w + (t : ℂ) * (z - w)) := by
            rw [integral_prod _ hF_int]
  rw [hLHS] at hmain
  have hcomb : 2 * (Real.pi * r ^ 2) * (∫ z in Metric.ball y r, (f z - μ) ^ 2) ≤
      16 * r ^ 2 * (Real.pi * r ^ 2) * ∫ u in Metric.ball y r, g u := by
    calc _ ≤ 4 * r ^ 2 * (4 * (Real.pi * r ^ 2) * ∫ u in Metric.ball y r, g u) := hmain.trans (mul_le_mul_of_nonneg_left hRHS (by positivity))
      _ = _ := by ring
  have hcomb' : (2 * (Real.pi * r ^ 2)) * (∫ z in Metric.ball y r, (f z - μ) ^ 2) ≤
      (2 * (Real.pi * r ^ 2)) * (8 * r ^ 2 * ∫ u in Metric.ball y r, g u) := by linarith
  exact le_of_mul_le_mul_left hcomb' (by positivity)

end GeoSlowDecay
