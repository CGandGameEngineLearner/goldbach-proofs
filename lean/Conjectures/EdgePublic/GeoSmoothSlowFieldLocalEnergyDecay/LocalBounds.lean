import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.SmoothTrunc

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### Local Euler-Lagrange equations, Keller-Osserman `|P|^2 ≤ 17`, Caccioppoli, and Poincaré -/

/-- `outside z r U V` holds with `g = 1` whenever `V` agrees with `U` outside `B_t(z)` (`0 < t < r`). -/
lemma outside_of_eq_outside {z : ℂ} {t r : ℝ} (ht : 0 < t) (htr : t < r) {U V : Field}
    (h1 : ∀ w : ℂ, t < dist w z → V.1 w = U.1 w)
    (h2 : ∀ w : ℂ, t < dist w z → V.2.1 w = U.2.1 w)
    (h3 : ∀ w : ℂ, t < dist w z → V.2.2 w = U.2.2 w) :
    outside z r U V := by
  refine ⟨t, fun _ => 1, ht, htr, contDiffOn_const, fun w hw => ?_⟩
  simp [h1 w hw, h2 w hw, h3 w hw]

/-- `C^∞` compactly supported bump around `z₀` inside `Metric.ball z₀ δ`. -/
def ballBump (z₀ : ℂ) (δ : ℝ) (w : ℂ) : ℝ :=
  smoothStep 0 1 ((δ ^ 2 - ((w - z₀).re ^ 2 + (w - z₀).im ^ 2)) / δ ^ 2)

lemma ballBump_contDiff (z₀ : ℂ) (δ : ℝ) : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (ballBump z₀ δ) :=
  (smoothStep_contDiff zero_lt_one).comp
    ((contDiff_const.sub (((Complex.reCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).pow 2 |>.add
      (((Complex.imCLM.contDiff.of_le le_top).comp (contDiff_id.sub contDiff_const)).pow 2))).div_const (δ ^ 2))

lemma ballBump_nonneg (z₀ : ℂ) (δ : ℝ) (w : ℂ) : 0 ≤ ballBump z₀ δ w :=
  (smoothStep_mem_Icc zero_lt_one _).1

lemma ballBump_zero_outside {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : δ ≤ dist w z₀) :
    ballBump z₀ δ w = 0 := by
  unfold ballBump; apply smoothStep_of_le
  have hsq : δ ^ 2 ≤ (w - z₀).re ^ 2 + (w - z₀).im ^ 2 := by
    have : δ ≤ ‖w - z₀‖ := by simpa [dist_eq_norm] using hw
    have : δ ^ 2 ≤ ‖w - z₀‖ ^ 2 := by nlinarith
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg δ)

lemma ballBump_pos_on_half {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : dist w z₀ ≤ δ / 2) :
    smoothStep 0 1 (3 / 4) ≤ ballBump z₀ δ w := by
  unfold ballBump
  have harg : (3 / 4 : ℝ) ≤ (δ ^ 2 - ((w - z₀).re ^ 2 + (w - z₀).im ^ 2)) / δ ^ 2 := by
    have hsq : (w - z₀).re ^ 2 + (w - z₀).im ^ 2 ≤ δ ^ 2 / 4 := by
      have : ‖w - z₀‖ ≤ δ / 2 := by simpa [dist_eq_norm] using hw
      have : ‖w - z₀‖ ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [norm_nonneg (w - z₀)]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    rw [le_div_iff₀ (sq_pos_of_pos hδ)]; linarith
  set y := (δ ^ 2 - ((w - z₀).re ^ 2 + (w - z₀).im ^ 2)) / δ ^ 2
  by_cases h1 : 1 ≤ y
  · rw [smoothStep_of_ge zero_lt_one h1]; exact (smoothStep_mem_Icc zero_lt_one (3 / 4)).2
  · push Not at h1
    have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
        smoothStep 0 1 a ≤ smoothStep 0 1 b := fun a b ha hab hb => by
      unfold smoothStep
      have hna : ¬ a ≤ 0 := not_le_of_gt ha; have hnb : ¬ b ≤ 0 := not_le_of_gt (lt_of_lt_of_le ha hab)
      have ha1 : ¬ 1 ≤ a := not_le_of_gt (lt_of_le_of_lt hab hb); have hb1 : ¬ 1 ≤ b := not_le_of_gt hb
      simp only [sub_zero]
      have he1 : expNegInvGlue a ≤ expNegInvGlue b := by
        simp only [expNegInvGlue, ite_eq_right hna, ite_eq_right hnb]
        exact Real.exp_le_exp.mpr (by have := inv_anti₀ ha hab; linarith)
      have he2 : expNegInvGlue (1 - b) ≤ expNegInvGlue (1 - a) := by
        simp only [expNegInvGlue, ite_eq_right (not_le_of_gt (sub_pos.mpr hb)),
          ite_eq_right (not_le_of_gt (sub_pos.mpr (lt_of_le_of_lt hab hb)))]
        exact Real.exp_le_exp.mpr (by have := inv_anti₀ (sub_pos.mpr hb) (by linarith : 1 - b ≤ 1 - a); linarith)
      have hpa : 0 < expNegInvGlue a := expNegInvGlue.pos_of_pos ha
      have hpb : 0 < expNegInvGlue b := expNegInvGlue.pos_of_pos (lt_of_lt_of_le ha hab)
      have hda : 0 < expNegInvGlue a + expNegInvGlue (1 - a) := by linarith [hpa, expNegInvGlue.pos_of_pos (sub_pos.mpr (lt_of_le_of_lt hab hb))]
      have hdb : 0 < expNegInvGlue b + expNegInvGlue (1 - b) := by linarith [hpb, expNegInvGlue.pos_of_pos (sub_pos.mpr hb)]
      rw [div_le_div_iff₀ hda hdb]
      have h12 : expNegInvGlue a * expNegInvGlue (1 - b) ≤ expNegInvGlue b * expNegInvGlue (1 - a) :=
        mul_le_mul he1 he2 (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
      linarith
    exact hmono (3 / 4) y (by norm_num) harg h1

lemma smoothStep_pos_of_gt {a b x : ℝ} (hab : a < b) (hx : a < x) : 0 < smoothStep a b x :=
  div_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hx)) (smoothStep_den_pos hab x)

/-- Fundamental lemma of calculus of variations on a disc `B_r(y)`. -/
lemma fundamental_var_ball {f : ℂ → ℝ} (hf : Continuous f) {y : ℂ} {t r : ℝ} (_ht : 0 < t) (htr : t < r)
    (hzero : ∀ φ : ℂ → ℝ, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ →
      (∀ w, t ≤ dist w y → φ w = 0) → (∫ w in Metric.ball y r, f w * φ w) = 0) :
    ∀ z ∈ Metric.ball y t, f z = 0 := by
  intro z hz
  by_contra hne
  have hpos_case : ∀ g : ℂ → ℝ, Continuous g →
      (∀ φ : ℂ → ℝ, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ →
        (∀ w, t ≤ dist w y → φ w = 0) → (∫ w in Metric.ball y r, g w * φ w) = 0) →
      0 < g z → False := by
    intro g hg hgz hpos
    have hdz : dist z y < t := Metric.mem_ball.mp hz
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g z / 2) (by linarith)
    let δ := min δ₁ (t - dist z y)
    have hδ : 0 < δ := lt_min hδ₁ (by linarith)
    let φ := ballBump z δ
    have hφ_cd := ballBump_contDiff z δ
    have hφ_supp : ∀ w, t ≤ dist w y → φ w = 0 := fun w hw => by
      apply ballBump_zero_outside hδ
      have := dist_triangle w z y
      linarith [min_le_right δ₁ (t - dist z y)]
    have h0 := hgz φ hφ_cd hφ_supp
    have hgφ_nn : ∀ w ∈ Metric.ball y r, 0 ≤ g w * φ w := fun w _ => by
      by_cases hw : dist w z < δ
      · have hgw := hball (hw.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at hgw
        exact mul_nonneg (by linarith [(abs_lt.mp hgw).1]) (ballBump_nonneg z δ w)
      · dsimp only [φ]; rw [ballBump_zero_outside hδ (le_of_not_gt hw), mul_zero]
    have hsub : Metric.ball z (δ / 2) ⊆ Metric.ball y r := fun w hw => by
      rw [Metric.mem_ball] at hw ⊢
      linarith [dist_triangle w z y, min_le_right δ₁ (t - dist z y)]
    have hc_pos : 0 < smoothStep 0 1 (3 / 4) := smoothStep_pos_of_gt zero_lt_one (by norm_num)
    have hint_gφ : IntegrableOn (fun w => g w * φ w) (Metric.ball y r) :=
      ((hg.mul hφ_cd.continuous).continuousOn.integrableOn_compact (isCompact_closedBall y r)).mono_set
        Metric.ball_subset_closedBall
    have hlow : (g z / 2) * smoothStep 0 1 (3 / 4) * (Real.pi * (δ / 2) ^ 2) ≤
        ∫ w in Metric.ball y r, g w * φ w := by
      have h1 : (∫ w in Metric.ball z (δ / 2), (g z / 2) * smoothStep 0 1 (3 / 4)) ≤
          ∫ w in Metric.ball z (δ / 2), g w * φ w := by
        refine setIntegral_mono_on
          (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
          (hint_gφ.mono_set hsub) measurableSet_ball fun w hw => ?_
        have hwd : dist w z < δ / 2 := Metric.mem_ball.mp hw
        have hgw := hball (by linarith [min_le_left δ₁ (t - dist z y)])
        rw [Real.dist_eq] at hgw
        exact mul_le_mul (by linarith [(abs_lt.mp hgw).1]) (ballBump_pos_on_half hδ hwd.le) hc_pos.le
          (by linarith [(abs_lt.mp hgw).1])
      have h2 : (∫ w in Metric.ball z (δ / 2), g w * φ w) ≤ ∫ w in Metric.ball y r, g w * φ w :=
        setIntegral_mono_set hint_gφ (ae_restrict_of_forall_mem measurableSet_ball hgφ_nn) (Eventually.of_forall hsub)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      have hvol : volume.real (Metric.ball z (δ / 2)) = Real.pi * (δ / 2) ^ 2 := by
        rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by linarith), ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
      rw [hvol] at h1; linarith
    have : 0 < (g z / 2) * smoothStep 0 1 (3 / 4) * (Real.pi * (δ / 2) ^ 2) := by positivity
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpos_case (fun w => -f w) hf.neg
      (fun φ hφ hs => by simp_rw [neg_mul]; rw [integral_neg, hzero φ hφ hs, neg_zero]) (by linarith)
  · exact hpos_case f hf hzero hgt

/-- First variation of a quartic polynomial `τ ↦ ∑_{k=0}^4 c_k τ^k` minimized at `0` vanishes. -/
private lemma quartic_min_zero_coeff {c0 c1 c2 c3 c4 : ℝ}
    (hmin : ∀ τ : ℝ, c0 ≤ c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4) : c1 = 0 := by
  have hd : HasDerivAt (fun τ : ℝ => c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4) c1 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) c0).add ((hasDerivAt_id (0 : ℝ)).const_mul c1)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul c2))
    have h2 := h1.add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul c3)
    have h3 := h2.add ((hasDerivAt_pow 4 (0 : ℝ)).const_mul c4)
    refine h3.congr_deriv ?_; norm_num
  have hloc : IsLocalMin (fun τ : ℝ => c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3 + c4 * τ ^ 4) 0 :=
    Eventually.of_forall fun τ => by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
        zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero] using hmin τ
  exact hloc.hasDerivAt_eq_zero hd

/-- First variation of a quadratic polynomial `τ ↦ c0 + c1 τ + c2 τ^2` minimized at `0` vanishes. -/
private lemma quad_min_zero_coeff {c0 c1 c2 : ℝ}
    (hmin : ∀ τ : ℝ, c0 ≤ c0 + c1 * τ + c2 * τ ^ 2) : c1 = 0 :=
  quartic_min_zero_coeff (c3 := 0) (c4 := 0) fun τ => by simpa using hmin τ

lemma covX_cont {U : Field} (hok : okS U) : Continuous (covX U) := by
  have heq : covX U = fun w => fderiv ℝ U.1 w 1 - Complex.I * (U.2.1 w : ℂ) * U.1 w :=
    funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.1.continuous)).mul hok.1.continuous)

lemma covY_cont {U : Field} (hok : okS U) : Continuous (covY U) := by
  have heq : covY U = fun w => fderiv ℝ U.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * U.1 w :=
    funext fun w => by unfold covY; rw [deriv_y_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.2.continuous)).mul hok.1.continuous)

lemma covX_cd {U : Field} (hok : okS U) : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (covX U) := by
  have heq : covX U = fun w => fderiv ℝ U.1 w 1 - Complex.I * (U.2.1 w : ℂ) * U.1 w :=
    funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hok.1.fderiv_right smTop_add_one_le)).sub
    ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp hok.2.1)).mul hok.1)

lemma covY_cd {U : Field} (hok : okS U) : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (covY U) := by
  have heq : covY U = fun w => fderiv ℝ U.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * U.1 w :=
    funext fun w => by unfold covY; rw [deriv_y_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp (hok.1.fderiv_right smTop_add_one_le)).sub
    ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp hok.2.2)).mul hok.1)

lemma int_on_ball {f : ℂ → ℝ} (hf : Continuous f) (y : ℂ) (r : ℝ) :
    IntegrableOn f (Metric.ball y r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall y r)).mono_set Metric.ball_subset_closedBall

/-- Weak Euler-Lagrange equation for `U.1` under any smooth perturbation `φ` supported in `B_t(y)`. -/
lemma localMin_el_scalar {s : ℝ} {h : ℂ → ℝ} (hh : Continuous h) {U : Field} (hok : okS U)
    (hmin : localMin s h U) {y : ℂ} {t r : ℝ} (ht : 0 < t) (htr : t < r)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ)
    (hsupp : ∀ w, t ≤ dist w y → φ w = 0) :
    let Φ : Field := (φ, U.2.1, U.2.2)
    (∫ w in Metric.ball y r,
      ((starRingEnd ℂ (covX U w) * covX Φ w).re + (starRingEnd ℂ (covY U w) * covY Φ w).re +
       (s / 2) * (‖U.1 w‖ ^ 2 - 1) * (starRingEnd ℂ (U.1 w) * φ w).re)) = 0 := by
  intro Φ
  have hnorm_sq_add : ∀ (a b : ℂ) (τ : ℝ),
      ‖a + (τ : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * τ * (starRingEnd ℂ a * b).re + τ ^ 2 * ‖b‖ ^ 2 := fun a b τ => by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hcov_add : ∀ (τ : ℝ) (w : ℂ),
      let V : Field := (fun z => U.1 z + (τ : ℂ) * φ z, U.2.1, U.2.2)
      covX V w = covX U w + (τ : ℂ) * covX Φ w ∧ covY V w = covY U w + (τ : ℂ) * covY Φ w := by
    intro τ w V
    have hU_d := hok.1.differentiable smTop_ne_zero
    have hφ_d := hφ.differentiable smTop_ne_zero
    constructor
    · unfold covX
      have h1 : HasDerivAt (fun a : ℝ => U.1 (w + (a : ℂ))) (fderiv ℝ U.1 w 1) 0 := by
        simpa only [one_mul] using hasDerivAt_line hU_d w (1 : ℂ)
      have h2 : HasDerivAt (fun a : ℝ => (τ : ℂ) * φ (w + (a : ℂ))) ((τ : ℂ) * fderiv ℝ φ w 1) 0 :=
        (by simpa only [one_mul] using hasDerivAt_line hφ_d w (1 : ℂ) :
          HasDerivAt (fun a : ℝ => φ (w + (a : ℂ))) (fderiv ℝ φ w 1) 0).const_mul (τ : ℂ)
      have h12 : HasDerivAt (fun a : ℝ => U.1 (w + (a : ℂ)) + (τ : ℂ) * φ (w + (a : ℂ)))
          (fderiv ℝ U.1 w 1 + (τ : ℂ) * fderiv ℝ φ w 1) 0 := h1.add h2
      dsimp only [V, Φ]
      rw [h12.deriv, deriv_x_eq_fderiv hU_d w, deriv_x_eq_fderiv hφ_d w]; ring
    · unfold covY
      have h1 := hasDerivAt_line hU_d w Complex.I
      have h2 := (hasDerivAt_line hφ_d w Complex.I).const_mul (τ : ℂ)
      have h12 : HasDerivAt (fun a : ℝ => U.1 (w + Complex.I * (a : ℂ)) + (τ : ℂ) * φ (w + Complex.I * (a : ℂ)))
          (fderiv ℝ U.1 w Complex.I + (τ : ℂ) * fderiv ℝ φ w Complex.I) 0 := h1.add h2
      dsimp only [V, Φ]
      rw [h12.deriv, deriv_y_eq_fderiv hU_d w, deriv_y_eq_fderiv hφ_d w]; ring
  let q1 : ℂ → ℝ := fun w => (starRingEnd ℂ (covX U w) * covX Φ w).re + (starRingEnd ℂ (covY U w) * covY Φ w).re +
    (s / 2) * (‖U.1 w‖ ^ 2 - 1) * (starRingEnd ℂ (U.1 w) * φ w).re
  let q2 : ℂ → ℝ := fun w => (‖covX Φ w‖ ^ 2 + ‖covY Φ w‖ ^ 2) / 2 +
    (s / 4) * ((‖U.1 w‖ ^ 2 - 1) * ‖φ w‖ ^ 2 + 2 * (starRingEnd ℂ (U.1 w) * φ w).re ^ 2)
  let q3 : ℂ → ℝ := fun w => (s / 2) * (starRingEnd ℂ (U.1 w) * φ w).re * ‖φ w‖ ^ 2
  let q4 : ℂ → ℝ := fun w => (s / 8) * ‖φ w‖ ^ 4
  have hokΦ : okS Φ := ⟨hφ, hok.2.1, hok.2.2⟩
  have hc0 : Continuous (fun w => dens s U w - h w * magB U w) :=
    (dens_cont hok).sub (hh.mul (magB_cont hok))
  have hc1 : Continuous q1 :=
    ((Complex.continuous_re.comp ((Complex.continuous_conj.comp (covX_cont hok)).mul (covX_cont hokΦ))).add
      (Complex.continuous_re.comp ((Complex.continuous_conj.comp (covY_cont hok)).mul (covY_cont hokΦ)))).add
      ((continuous_const.mul ((hok.1.continuous.norm.pow 2).sub continuous_const)).mul
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp hok.1.continuous).mul hφ.continuous)))
  have hc2 : Continuous q2 :=
    ((((covX_cont hokΦ).norm.pow 2).add ((covY_cont hokΦ).norm.pow 2)).div_const 2).add
      (continuous_const.mul ((((hok.1.continuous.norm.pow 2).sub continuous_const).mul (hφ.continuous.norm.pow 2)).add
        (continuous_const.mul ((Complex.continuous_re.comp ((Complex.continuous_conj.comp hok.1.continuous).mul hφ.continuous)).pow 2))))
  have hc3 : Continuous q3 :=
    (continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hok.1.continuous).mul hφ.continuous))).mul
      (hφ.continuous.norm.pow 2)
  have hc4 : Continuous q4 := continuous_const.mul (hφ.continuous.norm.pow 4)
  refine quartic_min_zero_coeff
    (c0 := ∫ w in Metric.ball y r, (dens s U w - h w * magB U w))
    (c1 := ∫ w in Metric.ball y r, q1 w) (c2 := ∫ w in Metric.ball y r, q2 w)
    (c3 := ∫ w in Metric.ball y r, q3 w) (c4 := ∫ w in Metric.ball y r, q4 w) fun τ => ?_
  let V : Field := (fun z => U.1 z + (τ : ℂ) * φ z, U.2.1, U.2.2)
  have hokV : okS V := ⟨hok.1.add (contDiff_const.mul hφ), hok.2.1, hok.2.2⟩
  have hout : outside y r U V := outside_of_eq_outside ht htr
    (fun w hw => by dsimp [V]; rw [hsupp w hw.le, mul_zero, add_zero]) (fun _ _ => rfl) (fun _ _ => rfl)
  have hle := hmin y r V (by linarith) hokV hout
  have hexp : ∀ w : ℂ, dens s V w - h w * magB V w =
      (dens s U w - h w * magB U w) + q1 w * τ + q2 w * τ ^ 2 + q3 w * τ ^ 3 + q4 w * τ ^ 4 := fun w => by
    obtain ⟨hx, hy⟩ := hcov_add τ w
    have hB : magB V w = magB U w := rfl
    unfold dens; rw [hx, hy, hB, hnorm_sq_add (covX U w) (covX Φ w) τ,
      hnorm_sq_add (covY U w) (covY Φ w) τ, hnorm_sq_add (U.1 w) (φ w) τ]
    dsimp only [q1, q2, q3, q4]; ring
  have hi0 := int_on_ball hc0 y r; have hi1 := int_on_ball hc1 y r; have hi2 := int_on_ball hc2 y r
  have hi3 := int_on_ball hc3 y r; have hi4 := int_on_ball hc4 y r
  have hgib : gibbs s h y r V =
      (∫ w in Metric.ball y r, (dens s U w - h w * magB U w)) +
      (∫ w in Metric.ball y r, q1 w) * τ + (∫ w in Metric.ball y r, q2 w) * τ ^ 2 +
      (∫ w in Metric.ball y r, q3 w) * τ ^ 3 + (∫ w in Metric.ball y r, q4 w) * τ ^ 4 := by
    unfold gibbs; simp_rw [hexp]
    have i4 := integral_add (μ := volume.restrict (Metric.ball y r))
      (f := fun w => dens s U w - h w * magB U w + q1 w * τ + q2 w * τ ^ 2 + q3 w * τ ^ 3) (g := fun w => q4 w * τ ^ 4)
      (int_on_ball (f := fun w => dens s U w - h w * magB U w + q1 w * τ + q2 w * τ ^ 2 + q3 w * τ ^ 3) ((((hc0.add (hc1.mul (continuous_const (y := τ)))).add (hc2.mul (continuous_const (y := τ ^ 2)))).add (hc3.mul (continuous_const (y := τ ^ 3))))) y r) (hi4.mul_const (τ ^ 4))
    have i3 := integral_add (μ := volume.restrict (Metric.ball y r))
      (f := fun w => dens s U w - h w * magB U w + q1 w * τ + q2 w * τ ^ 2) (g := fun w => q3 w * τ ^ 3)
      (int_on_ball (f := fun w => dens s U w - h w * magB U w + q1 w * τ + q2 w * τ ^ 2) (((hc0.add (hc1.mul (continuous_const (y := τ)))).add (hc2.mul (continuous_const (y := τ ^ 2))))) y r) (hi3.mul_const (τ ^ 3))
    have i2 := integral_add (μ := volume.restrict (Metric.ball y r))
      (f := fun w => dens s U w - h w * magB U w + q1 w * τ) (g := fun w => q2 w * τ ^ 2)
      (int_on_ball (f := fun w => dens s U w - h w * magB U w + q1 w * τ) (hc0.add (hc1.mul (continuous_const (y := τ)))) y r) (hi2.mul_const (τ ^ 2))
    have i1 := integral_add (μ := volume.restrict (Metric.ball y r))
      (f := fun w => dens s U w - h w * magB U w) (g := fun w => q1 w * τ) hi0 (hi1.mul_const τ)
    rw [i4, i3, i2, i1, integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
  rw [hgib] at hle; exact hle

lemma continuous_dx2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (dx f) := by
  have he : dx f = fun w => fderiv ℝ f w 1 := funext (deriv_x_eq_fderiv (hf.differentiable (by norm_num)))
  rw [he]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hf.continuous_fderiv (by norm_num))

lemma continuous_dy2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (dy f) := by
  have he : dy f = fun w => fderiv ℝ f w Complex.I := funext (deriv_y_eq_fderiv (hf.differentiable (by norm_num)))
  rw [he]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hf.continuous_fderiv (by norm_num))

/-- Pointwise Euler-Lagrange equation for the gauge field:
    `dx (B - h) = -j_y` and `dy (B - h) = j_x` on `B_t(y)` (`0 < t < r`). -/
lemma localMin_el_gauge {s : ℝ} {h : ℂ → ℝ} (hh : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) h)
    {U : Field} (hok : okS U) (hmin : localMin s h U) (y : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ z ∈ Metric.ball y r,
      dx (fun w => magB U w - h w) z = -(starRingEnd ℂ (U.1 z) * covY U z).im ∧
      dy (fun w => magB U w - h w) z = (starRingEnd ℂ (U.1 z) * covX U z).im := by
  intro z hz
  let t : ℝ := (dist z y + r) / 2
  have ht : 0 < t := by have := dist_nonneg (x := z) (y := y); dsimp [t]; linarith
  have htr : t < r := by dsimp [t]; linarith [Metric.mem_ball.mp hz]
  have hzt : z ∈ Metric.ball y t := by rw [Metric.mem_ball]; dsimp [t]; linarith [Metric.mem_ball.mp hz]
  have hBh_cd : ContDiff ℝ 2 (fun w => magB U w - h w) := by
    have hBx : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (dx U.2.2) := by
      have : dx U.2.2 = fun w => fderiv ℝ U.2.2 w 1 := funext (deriv_x_eq_fderiv (hok.2.2.differentiable smTop_ne_zero))
      rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp (hok.2.2.fderiv_right smTop_add_one_le)
    have hBy : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (dy U.2.1) := by
      have : dy U.2.1 = fun w => fderiv ℝ U.2.1 w Complex.I := funext (deriv_y_eq_fderiv (hok.2.1.differentiable smTop_ne_zero))
      rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp (hok.2.1.fderiv_right smTop_add_one_le)
    exact ((hBx.sub hBy).sub hh).of_le two_le_smTop
  have hdxBh_c : Continuous (dx (fun w => magB U w - h w)) := continuous_dx2 hBh_cd
  have hdyBh_c : Continuous (dy (fun w => magB U w - h w)) := continuous_dy2 hBh_cd
  have hAx_d := hok.2.1.differentiable smTop_ne_zero
  have hAy_d := hok.2.2.differentiable smTop_ne_zero
  have hBh_d := hBh_cd.differentiable (by norm_num)
  have hprod_dx : ∀ (a : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a →
      ∀ w, dx (fun u => (magB U u - h u) * a u) w = dx (fun u => magB U u - h u) w * a w + (magB U w - h w) * dx a w := by
    intro a ha w
    have h1 : HasDerivAt (fun u : ℝ => magB U (w + (u : ℂ)) - h (w + (u : ℂ))) (dx (fun u => magB U u - h u) w) 0 := by
      have hh1 : HasDerivAt (fun u : ℝ => (magB U (w + (u : ℂ)) - h (w + (u : ℂ)))) (fderiv ℝ (fun u => magB U u - h u) w 1) 0 := by
        simpa only [one_mul] using hasDerivAt_line hBh_d w (1 : ℂ)
      rwa [show dx (fun u => magB U u - h u) w = fderiv ℝ (fun u => magB U u - h u) w 1 from deriv_x_eq_fderiv hBh_d w]
    have h2 : HasDerivAt (fun u : ℝ => a (w + (u : ℂ))) (dx a w) 0 := by
      have ha1 : HasDerivAt (fun u : ℝ => a (w + (u : ℂ))) (fderiv ℝ a w 1) 0 := by
        simpa only [one_mul] using hasDerivAt_line (ha.differentiable smTop_ne_zero) w (1 : ℂ)
      rwa [show dx a w = fderiv ℝ a w 1 from deriv_x_eq_fderiv (ha.differentiable smTop_ne_zero) w]
    have hm : HasDerivAt (fun u : ℝ => (magB U (w + (u : ℂ)) - h (w + (u : ℂ))) * a (w + (u : ℂ)))
        (dx (fun u => magB U u - h u) w * a (w + ((0 : ℝ) : ℂ)) + (magB U (w + ((0 : ℝ) : ℂ)) - h (w + ((0 : ℝ) : ℂ))) * dx a w) 0 := h1.mul h2
    have hd := hm.deriv
    rw [Complex.ofReal_zero, add_zero] at hd
    exact hd
  have hprod_dy : ∀ (a : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a →
      ∀ w, dy (fun u => (magB U u - h u) * a u) w = dy (fun u => magB U u - h u) w * a w + (magB U w - h w) * dy a w := by
    intro a ha w
    have h1 : HasDerivAt (fun u : ℝ => magB U (w + Complex.I * (u : ℂ)) - h (w + Complex.I * (u : ℂ))) (dy (fun u => magB U u - h u) w) 0 := by
      have hh1 := hasDerivAt_line hBh_d w Complex.I
      rwa [show dy (fun u => magB U u - h u) w = fderiv ℝ (fun u => magB U u - h u) w Complex.I from deriv_y_eq_fderiv hBh_d w]
    have h2 : HasDerivAt (fun u : ℝ => a (w + Complex.I * (u : ℂ))) (dy a w) 0 := by
      have ha1 := hasDerivAt_line (ha.differentiable smTop_ne_zero) w Complex.I
      rwa [show dy a w = fderiv ℝ a w Complex.I from deriv_y_eq_fderiv (ha.differentiable smTop_ne_zero) w]
    have hm : HasDerivAt (fun u : ℝ => (magB U (w + Complex.I * (u : ℂ)) - h (w + Complex.I * (u : ℂ))) * a (w + Complex.I * (u : ℂ)))
        (dy (fun u => magB U u - h u) w * a (w + Complex.I * ((0 : ℝ) : ℂ)) + (magB U (w + Complex.I * ((0 : ℝ) : ℂ)) - h (w + Complex.I * ((0 : ℝ) : ℂ))) * dy a w) 0 := h1.mul h2
    have hd := hm.deriv
    rw [Complex.ofReal_zero, mul_zero, add_zero] at hd
    exact hd
  constructor
  · have hvar : ∀ (a : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a →
        (∀ w, t ≤ dist w y → a w = 0) →
        (∫ w in Metric.ball y r, (dx (fun u => magB U u - h u) w + (starRingEnd ℂ (U.1 w) * covY U w).im) * a w) = 0 := by
      intro a ha hsupp
      let jy : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covY U w).im
      have hda_c : Continuous (dx a) := continuous_dx2 (ha.of_le two_le_smTop)
      have hjy_c : Continuous jy := Complex.continuous_im.comp ((Complex.continuous_conj.comp hok.1.continuous).mul (covY_cont hok))
      have hquad : (∫ w in Metric.ball y r, (-jy w * a w + (magB U w - h w) * dx a w)) = 0 := by
        let q1 : ℂ → ℝ := fun w => -jy w * a w + (magB U w - h w) * dx a w
        let q2 : ℂ → ℝ := fun w => (‖U.1 w‖ ^ 2 * a w ^ 2 + dx a w ^ 2) / 2
        refine quad_min_zero_coeff
          (c0 := ∫ w in Metric.ball y r, (dens s U w - h w * magB U w))
          (c1 := ∫ w in Metric.ball y r, q1 w) (c2 := ∫ w in Metric.ball y r, q2 w) fun τ => ?_
        let V : Field := (U.1, U.2.1, fun w => U.2.2 w + τ * a w)
        have hokV : okS V := ⟨hok.1, hok.2.1, hok.2.2.add (contDiff_const.mul ha)⟩
        have hout : outside y r U V := outside_of_eq_outside ht htr (fun _ _ => rfl) (fun _ _ => rfl)
          (fun w hw => by dsimp [V]; rw [hsupp w hw.le, mul_zero, add_zero])
        have hle := hmin y r V hr hokV hout
        have hexp : ∀ w : ℂ, dens s V w - h w * magB V w =
            (dens s U w - h w * magB U w) + q1 w * τ + q2 w * τ ^ 2 := fun w => by
          have hcy : covY V w = covY U w - Complex.I * ((τ * a w : ℝ) : ℂ) * U.1 w := by
            unfold covY; dsimp [V]; push_cast; ring
          have hB : magB V w = magB U w + τ * dx a w := by
            unfold magB; dsimp [V]
            have h1 : HasDerivAt (fun u : ℝ => U.2.2 (w + (u : ℂ))) (dx U.2.2 w) 0 := by
              have hl : HasDerivAt (fun u : ℝ => U.2.2 (w + (u : ℂ))) (fderiv ℝ U.2.2 w 1) 0 := by
                simpa only [one_mul] using hasDerivAt_line hAy_d w (1 : ℂ)
              rwa [show dx U.2.2 w = fderiv ℝ U.2.2 w 1 from deriv_x_eq_fderiv hAy_d w]
            have h2 : HasDerivAt (fun u : ℝ => τ * a (w + (u : ℂ))) (τ * dx a w) 0 := by
              have hl : HasDerivAt (fun u : ℝ => a (w + (u : ℂ))) (fderiv ℝ a w 1) 0 := by
                simpa only [one_mul] using hasDerivAt_line (ha.differentiable smTop_ne_zero) w (1 : ℂ)
              rw [show dx a w = fderiv ℝ a w 1 from deriv_x_eq_fderiv (ha.differentiable smTop_ne_zero) w]
              exact hl.const_mul τ
            rw [show dx (fun w => U.2.2 w + τ * a w) w = dx U.2.2 w + τ * dx a w from (h1.add h2).deriv]; ring
          have hny : ‖covY V w‖ ^ 2 = ‖covY U w‖ ^ 2 - 2 * τ * a w * jy w + τ ^ 2 * (‖U.1 w‖ ^ 2 * a w ^ 2) := by
            rw [hcy]; dsimp only [jy]
            simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.conj_re, Complex.conj_im]
            ring
          unfold dens; rw [show covX V w = covX U w from rfl, hny, hB]
          dsimp only [q1, q2]; ring
        have hi0 := int_on_ball (f := fun w => dens s U w - h w * magB U w) ((dens_cont (s := s) hok).sub (hh.continuous.mul (magB_cont hok))) y r
        have hi1 := int_on_ball (f := q1) ((hjy_c.neg.mul ha.continuous).add (((magB_cont hok).sub hh.continuous).mul hda_c)) y r
        have hi2 := int_on_ball (f := q2) ((((hok.1.continuous.norm.pow 2).mul (ha.continuous.pow 2)).add (hda_c.pow 2)).div_const 2) y r
        have hgib : gibbs s h y r V = (∫ w in Metric.ball y r, (dens s U w - h w * magB U w)) +
            (∫ w in Metric.ball y r, q1 w) * τ + (∫ w in Metric.ball y r, q2 w) * τ ^ 2 := by
          unfold gibbs; simp_rw [hexp]
          have i2 := integral_add (μ := volume.restrict (Metric.ball y r))
            (f := fun w => dens s U w - h w * magB U w + q1 w * τ) (g := fun w => q2 w * τ ^ 2)
            (int_on_ball (f := fun w => dens s U w - h w * magB U w + q1 w * τ)
              (((dens_cont (s := s) hok).sub (hh.continuous.mul (magB_cont hok))).add
                (((hjy_c.neg.mul ha.continuous).add (((magB_cont hok).sub hh.continuous).mul hda_c)).mul (continuous_const (y := τ)))) y r)
            (hi2.mul_const (τ ^ 2))
          have i1 := integral_add (μ := volume.restrict (Metric.ball y r))
            (f := fun w => dens s U w - h w * magB U w) (g := fun w => q1 w * τ) hi0 (hi1.mul_const τ)
          rw [i2, i1, integral_mul_const, integral_mul_const]
        rw [hgib] at hle; exact hle
      have hgreen : (∫ w in Metric.ball y r, dx (fun u => (magB U u - h u) * a u) w) = 0 := by
        have hg := green_disc_center (P := fun _ => 0) (Q := fun u => (magB U u - h u) * a u)
          contDiff_const (hBh_cd.mul (ha.of_le two_le_smTop)) y hr.le
        have hdy0 : ∀ w, dy (fun _ : ℂ => (0 : ℝ)) w = 0 := fun _ => by unfold dy; simp
        simp_rw [hdy0, sub_zero] at hg; rw [hg]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ _ => by
          have hdist : t ≤ dist (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) y := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
          simp [hsupp _ hdist], intervalIntegral.integral_zero]
      have hibp : (∫ w in Metric.ball y r, (magB U w - h w) * dx a w) =
          -(∫ w in Metric.ball y r, dx (fun u => magB U u - h u) w * a w) := by
        simp_rw [hprod_dx a ha] at hgreen
        have ia := integral_add (f := fun w => dx (fun u => magB U u - h u) w * a w) (g := fun w => (magB U w - h w) * dx a w)
          (int_on_ball (hdxBh_c.mul ha.continuous) y r)
          (int_on_ball (((magB_cont hok).sub hh.continuous).mul hda_c) y r)
        rw [ia] at hgreen
        linarith
      have hsum : (∫ w in Metric.ball y r, (dx (fun u => magB U u - h u) w + jy w) * a w) =
          -(∫ w in Metric.ball y r, (-jy w * a w + (magB U w - h w) * dx a w)) := by
        have ia := integral_add (f := fun w => -jy w * a w) (g := fun w => (magB U w - h w) * dx a w)
          (int_on_ball (hjy_c.neg.mul ha.continuous) y r)
          (int_on_ball (((magB_cont hok).sub hh.continuous).mul hda_c) y r)
        rw [ia, hibp]
        have h1 : (∫ w in Metric.ball y r, (dx (fun u => magB U u - h u) w + jy w) * a w) =
            (∫ w in Metric.ball y r, dx (fun u => magB U u - h u) w * a w) + (∫ w in Metric.ball y r, jy w * a w) := by
          simp_rw [add_mul]; exact integral_add (int_on_ball (hdxBh_c.mul ha.continuous) y r) (int_on_ball (hjy_c.mul ha.continuous) y r)
        have h2 : (∫ w in Metric.ball y r, -jy w * a w) = -(∫ w in Metric.ball y r, jy w * a w) := by
          simp_rw [neg_mul]; exact integral_neg _
        linarith
      rw [hsum, hquad, neg_zero]
    have h0 := fundamental_var_ball
      (hdxBh_c.add (Complex.continuous_im.comp ((Complex.continuous_conj.comp hok.1.continuous).mul (covY_cont hok))))
      ht htr hvar z hzt
    change dx (fun u => magB U u - h u) z + (starRingEnd ℂ (U.1 z) * covY U z).im = 0 at h0
    linarith
  · have hvar : ∀ (a : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a →
        (∀ w, t ≤ dist w y → a w = 0) →
        (∫ w in Metric.ball y r, (dy (fun u => magB U u - h u) w - (starRingEnd ℂ (U.1 w) * covX U w).im) * a w) = 0 := by
      intro a ha hsupp
      let jx : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covX U w).im
      have hda_c : Continuous (dy a) := continuous_dy2 (ha.of_le two_le_smTop)
      have hjx_c : Continuous jx := Complex.continuous_im.comp ((Complex.continuous_conj.comp hok.1.continuous).mul (covX_cont hok))
      have hquad : (∫ w in Metric.ball y r, (-jx w * a w - (magB U w - h w) * dy a w)) = 0 := by
        let q1 : ℂ → ℝ := fun w => -jx w * a w - (magB U w - h w) * dy a w
        let q2 : ℂ → ℝ := fun w => (‖U.1 w‖ ^ 2 * a w ^ 2 + dy a w ^ 2) / 2
        refine quad_min_zero_coeff
          (c0 := ∫ w in Metric.ball y r, (dens s U w - h w * magB U w))
          (c1 := ∫ w in Metric.ball y r, q1 w) (c2 := ∫ w in Metric.ball y r, q2 w) fun τ => ?_
        let V : Field := (U.1, fun w => U.2.1 w + τ * a w, U.2.2)
        have hokV : okS V := ⟨hok.1, hok.2.1.add (contDiff_const.mul ha), hok.2.2⟩
        have hout : outside y r U V := outside_of_eq_outside ht htr (fun _ _ => rfl)
          (fun w hw => by dsimp [V]; rw [hsupp w hw.le, mul_zero, add_zero]) (fun _ _ => rfl)
        have hle := hmin y r V hr hokV hout
        have hexp : ∀ w : ℂ, dens s V w - h w * magB V w =
            (dens s U w - h w * magB U w) + q1 w * τ + q2 w * τ ^ 2 := fun w => by
          have hcx : covX V w = covX U w - Complex.I * ((τ * a w : ℝ) : ℂ) * U.1 w := by
            unfold covX; dsimp [V]; push_cast; ring
          have hB : magB V w = magB U w - τ * dy a w := by
            unfold magB; dsimp [V]
            have h1 : HasDerivAt (fun u : ℝ => U.2.1 (w + Complex.I * (u : ℂ))) (dy U.2.1 w) 0 := by
              have hl := hasDerivAt_line hAx_d w Complex.I
              rwa [show dy U.2.1 w = fderiv ℝ U.2.1 w Complex.I from deriv_y_eq_fderiv hAx_d w]
            have h2 : HasDerivAt (fun u : ℝ => τ * a (w + Complex.I * (u : ℂ))) (τ * dy a w) 0 := by
              have hl := hasDerivAt_line (ha.differentiable smTop_ne_zero) w Complex.I
              rw [show dy a w = fderiv ℝ a w Complex.I from deriv_y_eq_fderiv (ha.differentiable smTop_ne_zero) w]
              exact hl.const_mul τ
            rw [show dy (fun w => U.2.1 w + τ * a w) w = dy U.2.1 w + τ * dy a w from (h1.add h2).deriv]; ring
          have hnx : ‖covX V w‖ ^ 2 = ‖covX U w‖ ^ 2 - 2 * τ * a w * jx w + τ ^ 2 * (‖U.1 w‖ ^ 2 * a w ^ 2) := by
            rw [hcx]; dsimp only [jx]
            simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.conj_re, Complex.conj_im]
            ring
          unfold dens; rw [show covY V w = covY U w from rfl, hnx, hB]
          dsimp only [q1, q2]; ring
        have hi0 := int_on_ball (f := fun w => dens s U w - h w * magB U w) ((dens_cont (s := s) hok).sub (hh.continuous.mul (magB_cont hok))) y r
        have hi1 := int_on_ball (f := q1) ((hjx_c.neg.mul ha.continuous).sub (((magB_cont hok).sub hh.continuous).mul hda_c)) y r
        have hi2 := int_on_ball (f := q2) ((((hok.1.continuous.norm.pow 2).mul (ha.continuous.pow 2)).add (hda_c.pow 2)).div_const 2) y r
        have hgib : gibbs s h y r V = (∫ w in Metric.ball y r, (dens s U w - h w * magB U w)) +
            (∫ w in Metric.ball y r, q1 w) * τ + (∫ w in Metric.ball y r, q2 w) * τ ^ 2 := by
          unfold gibbs; simp_rw [hexp]
          have i2 := integral_add (μ := volume.restrict (Metric.ball y r))
            (f := fun w => dens s U w - h w * magB U w + q1 w * τ) (g := fun w => q2 w * τ ^ 2)
            (int_on_ball (f := fun w => dens s U w - h w * magB U w + q1 w * τ)
              (((dens_cont (s := s) hok).sub (hh.continuous.mul (magB_cont hok))).add
                (((hjx_c.neg.mul ha.continuous).sub (((magB_cont hok).sub hh.continuous).mul hda_c)).mul (continuous_const (y := τ)))) y r)
            (hi2.mul_const (τ ^ 2))
          have i1 := integral_add (μ := volume.restrict (Metric.ball y r))
            (f := fun w => dens s U w - h w * magB U w) (g := fun w => q1 w * τ) hi0 (hi1.mul_const τ)
          rw [i2, i1, integral_mul_const, integral_mul_const]
        rw [hgib] at hle; exact hle
      have hgreen : (∫ w in Metric.ball y r, -dy (fun u => (magB U u - h u) * a u) w) = 0 := by
        have hg := green_disc_center (P := fun u => (magB U u - h u) * a u) (Q := fun _ => 0)
          (hBh_cd.mul (ha.of_le two_le_smTop)) contDiff_const y hr.le
        have hdx0 : ∀ w, dx (fun _ : ℂ => (0 : ℝ)) w = 0 := fun _ => by unfold dx; simp
        simp_rw [hdx0, zero_sub] at hg; rw [hg]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ _ => by
          have hdist : t ≤ dist (y + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) y := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
          simp [hsupp _ hdist], intervalIntegral.integral_zero]
      have hibp : (∫ w in Metric.ball y r, -(magB U w - h w) * dy a w) =
          (∫ w in Metric.ball y r, dy (fun u => magB U u - h u) w * a w) := by
        rw [integral_neg] at hgreen
        have h0 : (∫ w in Metric.ball y r, dy (fun u => (magB U u - h u) * a u) w) = 0 := by linarith
        simp_rw [hprod_dy a ha] at h0
        have ia := integral_add (f := fun w => dy (fun u => magB U u - h u) w * a w) (g := fun w => (magB U w - h w) * dy a w)
          (int_on_ball (hdyBh_c.mul ha.continuous) y r)
          (int_on_ball (((magB_cont hok).sub hh.continuous).mul hda_c) y r)
        rw [ia] at h0
        have hneg : (∫ w in Metric.ball y r, -(magB U w - h w) * dy a w) =
            -(∫ w in Metric.ball y r, (magB U w - h w) * dy a w) := by
          simp_rw [neg_mul]; exact integral_neg _
        linarith
      have hsum : (∫ w in Metric.ball y r, (dy (fun u => magB U u - h u) w - jx w) * a w) =
          (∫ w in Metric.ball y r, (-jx w * a w - (magB U w - h w) * dy a w)) := by
        have h1 : (∫ w in Metric.ball y r, (dy (fun u => magB U u - h u) w - jx w) * a w) =
            (∫ w in Metric.ball y r, dy (fun u => magB U u - h u) w * a w) - (∫ w in Metric.ball y r, jx w * a w) := by
          simp_rw [sub_mul]; exact integral_sub (int_on_ball (hdyBh_c.mul ha.continuous) y r) (int_on_ball (hjx_c.mul ha.continuous) y r)
        have h2 : (∫ w in Metric.ball y r, (-jx w * a w - (magB U w - h w) * dy a w)) =
            -(∫ w in Metric.ball y r, jx w * a w) + (∫ w in Metric.ball y r, -(magB U w - h w) * dy a w) := by
          have heq : (fun w => -jx w * a w - (magB U w - h w) * dy a w) = fun w => -jx w * a w + (-(magB U w - h w)) * dy a w :=
            funext fun _ => by ring
          rw [heq]
          have ia := integral_add (f := fun w => -jx w * a w) (g := fun w => -(magB U w - h w) * dy a w)
            (int_on_ball (hjx_c.neg.mul ha.continuous) y r)
            (int_on_ball ((((magB_cont hok).sub hh.continuous).neg).mul hda_c) y r)
          rw [ia, show (∫ w in Metric.ball y r, -jx w * a w) = -(∫ w in Metric.ball y r, jx w * a w) by
              simp_rw [neg_mul]; exact integral_neg _]
        linarith
      rw [hsum, hquad]
    have h0 := fundamental_var_ball
      (hdyBh_c.sub (Complex.continuous_im.comp ((Complex.continuous_conj.comp hok.1.continuous).mul (covX_cont hok))))
      ht htr hvar z hzt
    change dy (fun u => magB U u - h u) z - (starRingEnd ℂ (U.1 z) * covX U z).im = 0 at h0
    linarith

/-- Pointwise Bochner-Weitzenböck inequality for `u(z) = ‖U.1 z‖^2`:
    `Δ u(z) = 2 (‖X‖^2 + ‖Y‖^2) + s (u(z) - 1) u(z)` for any local minimizer `U`. -/
lemma localMin_laplacian_norm_sq {s : ℝ} {h : ℂ → ℝ} (hh : Continuous h)
    {U : Field} (hok : okS U) (hmin : localMin s h U) (z : ℂ) :
    let u : ℂ → ℝ := fun w => ‖U.1 w‖ ^ 2
    dx (dx u) z + dy (dy u) z =
      2 * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) + s * (u z - 1) * u z := by
  intro u
  let X2 : ℂ → ℂ := fun w => covX (covX U, U.2.1, U.2.2) w
  let Y2 : ℂ → ℂ := fun w => covY (covY U, U.2.1, U.2.2) w
  have hX_cd := covX_cd hok
  have hY_cd := covY_cd hok
  have hX2_c : Continuous X2 := covX_cont ⟨hX_cd, hok.2.1, hok.2.2⟩
  have hY2_c : Continuous Y2 := covY_cont ⟨hY_cd, hok.2.1, hok.2.2⟩
  -- Covariant Leibniz rule: `dx (Re(conj a * b)) = Re(conj (D_x a) * b + conj a * D_x b)`
  have hcov_leib_x : ∀ (a b : ℂ → ℂ), Differentiable ℝ a → Differentiable ℝ b →
      ∀ w, dx (fun v => (starRingEnd ℂ (a v) * b v).re) w =
        (starRingEnd ℂ (covX (a, U.2.1, U.2.2) w) * b w + starRingEnd ℂ (a w) * covX (b, U.2.1, U.2.2) w).re := by
    intro a b ha hb w
    have h1 : HasDerivAt (fun t : ℝ => a (w + (t : ℂ))) (fderiv ℝ a w 1) 0 := by
      simpa only [one_mul] using hasDerivAt_line ha w (1 : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => b (w + (t : ℂ))) (fderiv ℝ b w 1) 0 := by
      simpa only [one_mul] using hasDerivAt_line hb w (1 : ℂ)
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1
    have hp : HasDerivAt (fun t : ℝ => (starRingEnd ℂ (a (w + (t : ℂ))) * b (w + (t : ℂ))).re)
        (starRingEnd ℂ (fderiv ℝ a w 1) * b (w + ((0 : ℝ) : ℂ)) +
          starRingEnd ℂ (a (w + ((0 : ℝ) : ℂ))) * fderiv ℝ b w 1).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hc.mul h2)
    have hax : deriv (fun t : ℝ => a (w + (t : ℂ))) 0 = fderiv ℝ a w 1 := deriv_x_eq_fderiv ha w
    have hbx : deriv (fun t : ℝ => b (w + (t : ℂ))) 0 = fderiv ℝ b w 1 := deriv_x_eq_fderiv hb w
    change deriv (fun t : ℝ => (starRingEnd ℂ (a (w + (t : ℂ))) * b (w + (t : ℂ))).re) 0 = _
    rw [hp.deriv]; unfold covX; rw [hax, hbx]
    simp only [Complex.ofReal_zero, add_zero, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcov_leib_y : ∀ (a b : ℂ → ℂ), Differentiable ℝ a → Differentiable ℝ b →
      ∀ w, dy (fun v => (starRingEnd ℂ (a v) * b v).re) w =
        (starRingEnd ℂ (covY (a, U.2.1, U.2.2) w) * b w + starRingEnd ℂ (a w) * covY (b, U.2.1, U.2.2) w).re := by
    intro a b ha hb w
    have h1 := hasDerivAt_line ha w Complex.I
    have h2 := hasDerivAt_line hb w Complex.I
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1
    have hp : HasDerivAt (fun t : ℝ => (starRingEnd ℂ (a (w + Complex.I * (t : ℂ))) * b (w + Complex.I * (t : ℂ))).re)
        (starRingEnd ℂ (fderiv ℝ a w Complex.I) * b (w + Complex.I * ((0 : ℝ) : ℂ)) +
          starRingEnd ℂ (a (w + Complex.I * ((0 : ℝ) : ℂ))) * fderiv ℝ b w Complex.I).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hc.mul h2)
    have hay : deriv (fun t : ℝ => a (w + Complex.I * (t : ℂ))) 0 = fderiv ℝ a w Complex.I := deriv_y_eq_fderiv ha w
    have hby : deriv (fun t : ℝ => b (w + Complex.I * (t : ℂ))) 0 = fderiv ℝ b w Complex.I := deriv_y_eq_fderiv hb w
    change deriv (fun t : ℝ => (starRingEnd ℂ (a (w + Complex.I * (t : ℂ))) * b (w + Complex.I * (t : ℂ))).re) 0 = _
    rw [hp.deriv]; unfold covY; rw [hay, hby]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- Pointwise E-L: `el = -X2 - Y2 + (s/2)(u - 1) U.1 = 0`!
  let el : ℂ → ℂ := fun w => -X2 w - Y2 w + ((s / 2) * (u w - 1) : ℝ) • U.1 w
  have hel_c : Continuous el :=
    (hX2_c.neg.sub hY2_c).add ((continuous_const.mul ((hok.1.continuous.norm.pow 2).sub continuous_const)).smul hok.1.continuous)
  have hel_pair : ∀ (φ : ℂ → ℂ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ →
      (∀ w, 1 ≤ dist w z → φ w = 0) →
      (∫ w in Metric.ball z 2, (starRingEnd ℂ (el w) * φ w).re) = 0 := by
    intro φ hφ hsupp
    have hweak := localMin_el_scalar hh hok hmin (y := z) (t := 1) (r := 2) one_pos (by norm_num) hφ hsupp
    let Px : ℂ → ℝ := fun w => (starRingEnd ℂ (covX U w) * φ w).re
    let Py : ℂ → ℝ := fun w => (starRingEnd ℂ (covY U w) * φ w).re
    have hPx_cd : ContDiff ℝ 2 Px :=
      ((Complex.reCLM.contDiff.of_le le_top).comp
        (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hX_cd).mul hφ)).of_le two_le_smTop
    have hPy_cd : ContDiff ℝ 2 Py :=
      ((Complex.reCLM.contDiff.of_le le_top).comp
        (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hY_cd).mul hφ)).of_le two_le_smTop
    have hg1 := green_disc_center (P := fun _ => 0) (Q := Px) (R := 2) contDiff_const hPx_cd z (by norm_num)
    have hg2 := green_disc_center (P := Py) (Q := fun _ => 0) (R := 2) hPy_cd contDiff_const z (by norm_num)
    have hdy0 : ∀ w, dy (fun _ : ℂ => (0 : ℝ)) w = 0 := fun _ => by unfold dy; simp
    have hdx0 : ∀ w, dx (fun _ : ℂ => (0 : ℝ)) w = 0 := fun _ => by unfold dx; simp
    have hbd_dist : ∀ θ : ℝ, 1 ≤ dist (z + (2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) z := fun θ => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      norm_num
    have hI1 : (∫ w in Metric.ball z 2, dx Px w) = 0 := by
      simp_rw [hdy0, sub_zero] at hg1; rw [hg1]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ _ => by simp [Px, hsupp _ (hbd_dist θ)],
        intervalIntegral.integral_zero]
    have hI2 : (∫ w in Metric.ball z 2, dy Py w) = 0 := by
      simp_rw [hdx0, zero_sub] at hg2; rw [integral_neg] at hg2
      have hz0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 : ℝ) * (-Py (z + ((2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.sin θ + 0 * Real.cos θ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ _ => by simp [Py, hsupp _ (hbd_dist θ)],
          intervalIntegral.integral_zero]
      rw [hz0] at hg2; linarith
    have hsum_eq : ∀ w : ℂ, (starRingEnd ℂ (el w) * φ w).re =
        ((starRingEnd ℂ (covX U w) * covX (φ, U.2.1, U.2.2) w).re +
         (starRingEnd ℂ (covY U w) * covY (φ, U.2.1, U.2.2) w).re +
         (s / 2) * (u w - 1) * (starRingEnd ℂ (U.1 w) * φ w).re) - dx Px w - dy Py w := fun w => by
      rw [hcov_leib_x (covX U) φ (hX_cd.differentiable smTop_ne_zero) (hφ.differentiable smTop_ne_zero) w,
        hcov_leib_y (covY U) φ (hY_cd.differentiable smTop_ne_zero) (hφ.differentiable smTop_ne_zero) w]
      dsimp only [el, X2, Y2, u, Complex.real_smul]
      simp only [map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.sub_re,
        Complex.neg_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp_rw [hsum_eq]
    have hc_weak : Continuous (fun w => (starRingEnd ℂ (covX U w) * covX (φ, U.2.1, U.2.2) w).re +
        (starRingEnd ℂ (covY U w) * covY (φ, U.2.1, U.2.2) w).re +
        (s / 2) * (u w - 1) * (starRingEnd ℂ (U.1 w) * φ w).re) :=
      ((Complex.continuous_re.comp ((Complex.continuous_conj.comp (covX_cont hok)).mul (covX_cont (U := (φ, U.2.1, U.2.2)) ⟨hφ, hok.2.1, hok.2.2⟩))).add
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp (covY_cont hok)).mul (covY_cont (U := (φ, U.2.1, U.2.2)) ⟨hφ, hok.2.1, hok.2.2⟩)))).add
        ((continuous_const.mul ((hok.1.continuous.norm.pow 2).sub continuous_const)).mul
          (Complex.continuous_re.comp ((Complex.continuous_conj.comp hok.1.continuous).mul hφ.continuous)))
    have is1 := integral_sub (μ := volume.restrict (Metric.ball z 2))
      (f := fun w => ((starRingEnd ℂ (covX U w) * covX (φ, U.2.1, U.2.2) w).re +
        (starRingEnd ℂ (covY U w) * covY (φ, U.2.1, U.2.2) w).re +
        (s / 2) * (u w - 1) * (starRingEnd ℂ (U.1 w) * φ w).re) - dx Px w)
      (g := fun w => dy Py w)
      (int_on_ball (hc_weak.sub (continuous_dx2 hPx_cd)) z 2) (int_on_ball (continuous_dy2 hPy_cd) z 2)
    have is2 := integral_sub (μ := volume.restrict (Metric.ball z 2))
      (f := fun w => (starRingEnd ℂ (covX U w) * covX (φ, U.2.1, U.2.2) w).re +
        (starRingEnd ℂ (covY U w) * covY (φ, U.2.1, U.2.2) w).re +
        (s / 2) * (u w - 1) * (starRingEnd ℂ (U.1 w) * φ w).re)
      (g := fun w => dx Px w)
      (int_on_ball hc_weak z 2) (int_on_ball (continuous_dx2 hPx_cd) z 2)
    rw [is1, is2, hweak, hI1, hI2]
    ring
  have hel_re : (el z).re = 0 := fundamental_var_ball (Complex.continuous_re.comp hel_c) one_pos (by norm_num : (1 : ℝ) < 2)
    (fun φ hφ hs => by
      have h := hel_pair (fun w => (φ w : ℂ)) (Complex.ofRealCLM.contDiff.of_le le_top |>.comp hφ)
        (fun w hw => by simp [hs w hw])
      simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im] using h) z (Metric.mem_ball_self one_pos)
  have hel_im : (el z).im = 0 := fundamental_var_ball (Complex.continuous_im.comp hel_c) one_pos (by norm_num : (1 : ℝ) < 2)
    (fun φ hφ hs => by
      have h := hel_pair (fun w => (φ w : ℂ) * Complex.I)
        ((Complex.ofRealCLM.contDiff.of_le le_top |>.comp hφ).mul contDiff_const)
        (fun w hw => by simp [hs w hw])
      simpa [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] using h) z (Metric.mem_ball_self one_pos)
  have hel_zero : el z = 0 := Complex.ext hel_re hel_im
  have hXY_eq : X2 z + Y2 z = ((s / 2) * (u z - 1) : ℝ) • U.1 z := by
    have : -X2 z - Y2 z + ((s / 2) * (u z - 1) : ℝ) • U.1 z = 0 := hel_zero
    linear_combination -this
  have hdx_u : dx u = fun w => 2 * (starRingEnd ℂ (U.1 w) * covX U w).re := funext fun w => by
    have heq : u = fun v => (starRingEnd ℂ (U.1 v) * U.1 v).re := funext fun v => by
      dsimp [u]; simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [heq, hcov_leib_x U.1 U.1 (hok.1.differentiable smTop_ne_zero) (hok.1.differentiable smTop_ne_zero) w]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hdy_u : dy u = fun w => 2 * (starRingEnd ℂ (U.1 w) * covY U w).re := funext fun w => by
    have heq : u = fun v => (starRingEnd ℂ (U.1 v) * U.1 v).re := funext fun v => by
      dsimp [u]; simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [heq, hcov_leib_y U.1 U.1 (hok.1.differentiable smTop_ne_zero) (hok.1.differentiable smTop_ne_zero) w]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hdxx : dx (dx u) z = 2 * (‖covX U z‖ ^ 2 + (starRingEnd ℂ (U.1 z) * X2 z).re) := by
    rw [hdx_u]
    have hmul : dx (fun w => 2 * (starRingEnd ℂ (U.1 w) * covX U w).re) z =
        2 * dx (fun w => (starRingEnd ℂ (U.1 w) * covX U w).re) z := by
      unfold dx; exact deriv_const_mul 2 (by
        have h1 : Differentiable ℝ (fun w => (starRingEnd ℂ (U.1 w) * covX U w).re) :=
          Complex.reCLM.differentiable.comp ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp
            (hok.1.differentiable smTop_ne_zero)).mul (hX_cd.differentiable smTop_ne_zero))
        exact (by simpa only [one_mul] using hasDerivAt_line h1 z (1 : ℂ) :
          HasDerivAt (fun t : ℝ => (starRingEnd ℂ (U.1 (z + (t : ℂ))) * covX U (z + (t : ℂ))).re)
            (fderiv ℝ (fun w => (starRingEnd ℂ (U.1 w) * covX U w).re) z 1) 0).differentiableAt)
    rw [hmul, hcov_leib_x U.1 (covX U) (hok.1.differentiable smTop_ne_zero) (hX_cd.differentiable smTop_ne_zero) z]
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, X2]
  have hdyy : dy (dy u) z = 2 * (‖covY U z‖ ^ 2 + (starRingEnd ℂ (U.1 z) * Y2 z).re) := by
    rw [hdy_u]
    have hmul : dy (fun w => 2 * (starRingEnd ℂ (U.1 w) * covY U w).re) z =
        2 * dy (fun w => (starRingEnd ℂ (U.1 w) * covY U w).re) z := by
      unfold dy; exact deriv_const_mul 2 (by
        have h1 : Differentiable ℝ (fun w => (starRingEnd ℂ (U.1 w) * covY U w).re) :=
          Complex.reCLM.differentiable.comp ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp
            (hok.1.differentiable smTop_ne_zero)).mul (hY_cd.differentiable smTop_ne_zero))
        exact (hasDerivAt_line h1 z Complex.I).differentiableAt)
    rw [hmul, hcov_leib_y U.1 (covY U) (hok.1.differentiable smTop_ne_zero) (hY_cd.differentiable smTop_ne_zero) z]
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, Y2]
  rw [hdxx, hdyy]
  have hdot : (starRingEnd ℂ (U.1 z) * X2 z).re + (starRingEnd ℂ (U.1 z) * Y2 z).re =
      (s / 2) * (u z - 1) * u z := by
    rw [← Complex.add_re, ← mul_add, hXY_eq, Complex.real_smul,
      show starRingEnd ℂ (U.1 z) * (((s / 2) * (u z - 1) : ℝ) * U.1 z) =
        (((s / 2) * (u z - 1) : ℝ) : ℂ) * (starRingEnd ℂ (U.1 z) * U.1 z) by ring,
      mul_comm (starRingEnd ℂ (U.1 z)), Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith

/-- Uniform Keller-Osserman bound: `‖U.1 y‖ ^ 2 ≤ 17` everywhere for ANY local minimizer `U` (`s ≥ 1`). -/
theorem localMin_norm_sq_le_17 {s : ℝ} (hs : 1 ≤ s) {h : ℂ → ℝ} (hh : Continuous h)
    {U : Field} (hok : okS U) (hmin : localMin s h U) (y : ℂ) :
    ‖U.1 y‖ ^ 2 ≤ 17 := by
  let C0 : ℝ := 256 / s
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  let q : ℂ → ℝ := fun z => 4 - ((z - y).re ^ 2 + (z - y).im ^ 2)
  let w : ℂ → ℝ := fun z => 1 + C0 / (q z) ^ 2
  let u : ℂ → ℝ := fun z => ‖U.1 z‖ ^ 2
  let f : ℂ → ℝ := fun z => u z - w z
  have hq_eq : ∀ z, q z = 4 - ‖z - y‖ ^ 2 := fun z => by
    dsimp [q]; rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; ring
  have hq_pos : ∀ z ∈ Metric.ball y 2, 0 < q z ∧ q z ≤ 4 := fun z hz => by
    rw [hq_eq]; have : ‖z - y‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    exact ⟨by nlinarith [norm_nonneg (z - y)], by nlinarith [norm_nonneg (z - y)]⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall y 2).exists_bound_of_continuousOn
    (hok.1.continuous.norm.pow 2).continuousOn
  -- Clean radius `r` with `0 < r < 2` such that `w z > M` for `r ≤ ‖z - y‖ < 2`!
  let M1 : ℝ := max M (C0 + 2)
  have hM1_pos : 0 < M1 := by positivity
  have hCM1 : C0 / M1 < 1 := (div_lt_one hM1_pos).mpr (by linarith [le_max_right M (C0 + 2)])
  let δ : ℝ := Real.sqrt (C0 / M1)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hC0_pos hM1_pos)
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]; rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by positivity) hCM1
  let r : ℝ := Real.sqrt (4 - δ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_lt2 : r < 2 := by
    dsimp [r]; rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hfy_le : f y ≤ M1 := by
    have : u y ≤ M := by
      have := hM y (Metric.mem_closedBall_self (by norm_num))
      dsimp only [Pi.pow_apply] at this
      rwa [Real.norm_of_nonneg (sq_nonneg _)] at this
    dsimp [f, w]; linarith [div_pos hC0_pos (sq_pos_of_pos (hq_pos y (Metric.mem_ball_self two_pos)).1), le_max_left M (C0 + 2)]
  have hf_cont : ContinuousOn f (Metric.closedBall y r) := by
    refine (hok.1.continuous.norm.pow 2).continuousOn.sub ?_
    refine continuousOn_const.add (continuousOn_const.div ?_ fun z hz => ?_)
    · exact ((continuous_const.sub (((Complex.continuous_re.comp (continuous_id.sub continuous_const)).pow 2).add
        ((Complex.continuous_im.comp (continuous_id.sub continuous_const)).pow 2))).pow 2).continuousOn
    · have hnm : ‖z - y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hpos : 0 < q z := by
        rw [hq_eq]; have : ‖z - y‖ ^ 2 ≤ 4 - δ := by nlinarith [Real.sq_sqrt (show 0 ≤ 4 - δ by linarith), norm_nonneg (z - y)]
        linarith
      exact (sq_pos_of_pos hpos).ne'
  obtain ⟨z0, hz0_mem, hz0_max⟩ := (isCompact_closedBall y r).exists_isMaxOn
    ⟨y, Metric.mem_closedBall_self hr_pos.le⟩ hf_cont
  -- Check `f z < 0` for `r ≤ ‖z - y‖ < 2`!
  have hf_neg_bdry : ∀ z ∈ Metric.ball y 2, r ≤ dist z y → f z < 0 := fun z hz hge => by
    have hq_le : q z ≤ δ := by
      rw [hq_eq]; have : r ≤ ‖z - y‖ := by simpa [dist_eq_norm] using hge
      have : 4 - δ ≤ ‖z - y‖ ^ 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ 4 - δ by linarith)]
      linarith
    have hq_p := (hq_pos z hz).1
    have hw_gt : M1 < w z := by
      dsimp [w]
      have hsq : q z ^ 2 ≤ C0 / M1 := by
        have := Real.sq_sqrt (div_pos hC0_pos hM1_pos).le; nlinarith
      have : M1 ≤ C0 / q z ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hq_p)]; have := (le_div_iff₀ hM1_pos).mp hsq; linarith
      linarith
    have hu_le : u z ≤ M1 := by
      have := hM z (Metric.ball_subset_closedBall hz)
      dsimp only [Pi.pow_apply] at this
      rw [Real.norm_of_nonneg (sq_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    dsimp [f]; linarith
  have hf_le_z0 : f y ≤ f z0 := hz0_max (Metric.mem_closedBall_self hr_pos.le)
  -- Show `f z0 ≤ 0`!
  have hf_z0_le : f z0 ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hz0_b2 : z0 ∈ Metric.ball y 2 := by
      have : dist z0 y ≤ r := Metric.mem_closedBall.mp hz0_mem
      exact Metric.mem_ball.mpr (lt_of_le_of_lt this hr_lt2)
    have hz0_int : z0 ∈ Metric.ball y r := by
      rw [Metric.mem_ball]
      have hle : dist z0 y ≤ r := Metric.mem_closedBall.mp hz0_mem
      refine lt_of_le_of_ne hle fun heq => ?_
      linarith [hf_neg_bdry z0 hz0_b2 heq.symm.le]
    have hloc : IsLocalMax f z0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz0_int] with z hz
      exact hz0_max (Metric.ball_subset_closedBall hz)
    -- 1D second-derivative test at local max `0`: `f''(0) ≤ 0`!
    have h2nd_neg : ∀ (g : ℝ → ℝ), ContDiffAt ℝ 2 g 0 → IsLocalMax g 0 → deriv (deriv g) 0 ≤ 0 := fun g hg hlm => by
      by_contra hgp; push Not at hgp
      have hd1 : deriv g 0 = 0 := hlm.hasDerivAt_eq_zero ((hg.differentiableAt (by norm_num)).hasDerivAt)
      have hcd1_ev : ∀ᶠ t : ℝ in nhds 0, ContDiffAt ℝ 2 g t := hg.eventually (by norm_num)
      have hdg_cd : ∀ (k : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 k t → ContDiffAt ℝ 1 (deriv k) t := fun k t ht => by
        have hfd : ContDiffAt ℝ 1 (fderiv ℝ k) t := ht.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        have hev : (fun x : ℝ => fderiv ℝ k x 1) =ᶠ[nhds t] deriv k :=
          (ht.eventually (by norm_num)).mono fun x hx =>
            ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).deriv.symm
        exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t hfd).congr_of_eventuallyEq hev.symm
      have hpos_ev : ∀ᶠ t : ℝ in nhds 0, 0 < deriv (deriv g) t := by
        have hdg := hdg_cd g 0 hg
        have hfd2 := hdg.continuousAt_fderiv one_ne_zero
        have hev2 : (fun x : ℝ => fderiv ℝ (deriv g) x 1) =ᶠ[nhds 0] deriv (deriv g) :=
          (hdg.eventually (by norm_num)).mono fun x hx =>
            ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).deriv.symm
        have hcd2 : ContinuousAt (deriv (deriv g)) 0 :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp hfd2).congr hev2
        exact hcd2.eventually (isOpen_Ioi.mem_nhds hgp)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((hlm.and hpos_ev).and hcd1_ev)
      have hdiff_g : ∀ x, dist x 0 < ε → DifferentiableAt ℝ g x := fun x hx => (hball hx).2.differentiableAt (by norm_num)
      have hdiff_dg : ∀ x, dist x 0 < ε → DifferentiableAt ℝ (deriv g) x := fun x hx =>
        (hdg_cd g x (hball hx).2).differentiableAt one_ne_zero
      have hderiv_dg_pos : ∀ t ∈ Ioo (0 : ℝ) (ε / 2), 0 < deriv g t := fun t ht => by
        obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope (deriv g) ht.1
          (fun x hx => (hdiff_dg x (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2, ht.2])).continuousAt.continuousWithinAt)
          (fun x hx => (hdiff_dg x (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2, ht.2])).differentiableWithinAt)
        have hcd : dist c 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2, ht.2]
        rw [hd1, sub_zero, sub_zero] at heq
        exact (div_pos_iff_of_pos_right ht.1).mp (by linarith [(hball hcd).1.2])
      obtain ⟨c2, hc2, heqc2⟩ := exists_deriv_eq_slope g (by linarith : (0 : ℝ) < ε / 2)
        (fun x hx => (hdiff_g x (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2])).continuousAt.continuousWithinAt)
        (fun x hx => (hdiff_g x (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2])).differentiableWithinAt)
      have hpos_g : 0 < deriv g c2 := hderiv_dg_pos c2 hc2
      rw [sub_zero] at heqc2
      have hle_g := (hball (show dist (ε / 2) 0 < ε by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)).1.1
      have : g 0 < g (ε / 2) := by
        have hpos_div : 0 < (g (ε / 2) - g 0) / (ε / 2) := heqc2 ▸ hpos_g
        have hsub_pos : 0 < g (ε / 2) - g 0 := (div_pos_iff_of_pos_right (by linarith : 0 < ε / 2)).mp hpos_div
        linarith
      linarith
    have hq0 : 0 < q z0 ∧ q z0 ≤ 4 := hq_pos z0 hz0_b2
    have hline_f : ∀ (d : ℂ), deriv (deriv (fun t : ℝ => u (z0 + d * (t : ℂ)))) 0 ≤
        deriv (deriv (fun t : ℝ => w (z0 + d * (t : ℂ)))) 0 := fun d => by
      have hu_cd : ContDiffAt ℝ 2 (fun t : ℝ => u (z0 + d * (t : ℂ))) 0 := by
        have hlin : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => z0 + d * (t : ℂ)) :=
          contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.of_le le_top))
        have h1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t : ℝ => (U.1 (z0 + d * (t : ℂ))).re ^ 2 + (U.1 (z0 + d * (t : ℂ))).im ^ 2) :=
          (((Complex.reCLM.contDiff.of_le le_top).comp (hok.1.comp hlin)).pow 2).add
            (((Complex.imCLM.contDiff.of_le le_top).comp (hok.1.comp hlin)).pow 2)
        have heq : (fun t : ℝ => u (z0 + d * (t : ℂ))) = fun t : ℝ => (U.1 (z0 + d * (t : ℂ))).re ^ 2 + (U.1 (z0 + d * (t : ℂ))).im ^ 2 :=
          funext fun t => by dsimp [u]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [heq]; exact (h1.of_le two_le_smTop).contDiffAt
      have hw_cd : ContDiffAt ℝ 2 (fun t : ℝ => w (z0 + d * (t : ℂ))) 0 := by
        have hlin : ContDiff ℝ 2 (fun t : ℝ => z0 + d * (t : ℂ)) :=
          contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
        have hq_cd : ContDiffAt ℝ 2 (fun t : ℝ => q (z0 + d * (t : ℂ))) 0 :=
          (contDiff_const.sub (((Complex.reCLM.contDiff.comp (hlin.sub contDiff_const)).pow 2).add
            ((Complex.imCLM.contDiff.comp (hlin.sub contDiff_const)).pow 2))).contDiffAt
        exact contDiffAt_const.add (contDiffAt_const.div (hq_cd.pow 2) (by simpa using (sq_pos_of_pos hq0.1).ne'))
      have hlm : IsLocalMax (fun t : ℝ => f (z0 + d * (t : ℂ))) 0 := by
        have hc : ContinuousAt (fun t : ℝ => z0 + d * (t : ℂ)) 0 := by fun_prop
        have hloc' : ∀ᶠ y : ℂ in nhds z0, f y ≤ f z0 := hloc
        have hev : ∀ᶠ t : ℝ in nhds 0, f (z0 + d * (t : ℂ)) ≤ f z0 :=
          hc.eventually (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hloc')
        simpa only [IsLocalMax, IsMaxFilter, Complex.ofReal_zero, mul_zero, add_zero] using hev
      have hle0 := h2nd_neg (fun t => u (z0 + d * (t : ℂ)) - w (z0 + d * (t : ℂ))) (hu_cd.sub hw_cd) hlm
      have hsub_ev : ∀ᶠ t : ℝ in nhds 0,
          deriv (fun s : ℝ => u (z0 + d * (s : ℂ)) - w (z0 + d * (s : ℂ))) t =
          deriv (fun s : ℝ => u (z0 + d * (s : ℂ))) t - deriv (fun s : ℝ => w (z0 + d * (s : ℂ))) t := by
        filter_upwards [(hu_cd.eventually (by norm_num)).and (hw_cd.eventually (by norm_num))] with t ⟨hu', hw'⟩
        exact deriv_sub (hu'.differentiableAt (by norm_num)) (hw'.differentiableAt (by norm_num))
      have hdu_d : DifferentiableAt ℝ (deriv (fun s : ℝ => u (z0 + d * (s : ℂ)))) 0 := by
        have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun s : ℝ => u (z0 + d * (s : ℂ)))) 0 :=
          hu_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        have hev : (fun x : ℝ => fderiv ℝ (fun s : ℝ => u (z0 + d * (s : ℂ))) x 1) =ᶠ[nhds 0]
            deriv (fun s : ℝ => u (z0 + d * (s : ℂ))) :=
          (hu_cd.eventually (by norm_num)).mono fun x hx =>
            ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).deriv.symm
        exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hfd).congr_of_eventuallyEq hev.symm).differentiableAt one_ne_zero
      have hdw_d : DifferentiableAt ℝ (deriv (fun s : ℝ => w (z0 + d * (s : ℂ)))) 0 := by
        have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun s : ℝ => w (z0 + d * (s : ℂ)))) 0 :=
          hw_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
        have hev : (fun x : ℝ => fderiv ℝ (fun s : ℝ => w (z0 + d * (s : ℂ))) x 1) =ᶠ[nhds 0]
            deriv (fun s : ℝ => w (z0 + d * (s : ℂ))) :=
          (hw_cd.eventually (by norm_num)).mono fun x hx =>
            ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).deriv.symm
        exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hfd).congr_of_eventuallyEq hev.symm).differentiableAt one_ne_zero
      have hds : deriv (fun x => deriv (fun s : ℝ => u (z0 + d * (s : ℂ))) x - deriv (fun s : ℝ => w (z0 + d * (s : ℂ))) x) 0 =
          deriv (deriv (fun s : ℝ => u (z0 + d * (s : ℂ)))) 0 - deriv (deriv (fun s : ℝ => w (z0 + d * (s : ℂ)))) 0 :=
        deriv_sub hdu_d hdw_d
      rw [Filter.EventuallyEq.deriv_eq hsub_ev, hds] at hle0
      linarith
    have hdd_line : ∀ (g : ℂ → ℝ) (d : ℂ),
        deriv (fun s : ℝ => (fun v => deriv (fun t : ℝ => g (v + d * (t : ℂ))) 0) (z0 + d * (s : ℂ))) 0 =
        deriv (deriv (fun t : ℝ => g (z0 + d * (t : ℂ)))) 0 := fun g d => by
      have heq : (fun s : ℝ => deriv (fun t : ℝ => g ((z0 + d * (s : ℂ)) + d * (t : ℂ))) 0) =
          deriv (fun t : ℝ => g (z0 + d * (t : ℂ))) := funext fun s => by
        have h1 : (fun t : ℝ => g ((z0 + d * (s : ℂ)) + d * (t : ℂ))) =
            fun t : ℝ => g (z0 + d * ((s + t : ℝ) : ℂ)) := funext fun t => by push_cast; ring_nf
        rw [h1]; exact (deriv_comp_const_add (fun r : ℝ => g (z0 + d * (r : ℂ))) s 0).trans (by simp)
      rw [heq]
    have hlap_f : dx (dx u) z0 + dy (dy u) z0 ≤ dx (dx w) z0 + dy (dy w) z0 := by
      have h1 := hline_f 1
      have h2 := hline_f Complex.I
      have heqx : ∀ g : ℂ → ℝ, dx (dx g) z0 = deriv (deriv (fun t : ℝ => g (z0 + 1 * (t : ℂ)))) 0 := fun g => by
        have h := hdd_line g 1; unfold dx; simpa only [one_mul] using h
      have heqy : ∀ g : ℂ → ℝ, dy (dy g) z0 = deriv (deriv (fun t : ℝ => g (z0 + Complex.I * (t : ℂ)))) 0 := fun g =>
        hdd_line g Complex.I
      rw [heqx u, heqy u, heqx w, heqy w]; linarith
    have hqz_x : ∀ z, HasDerivAt (fun t : ℝ => q (z + (t : ℂ))) (-2 * (z - y).re) 0 := fun z => by
      have he : (fun t : ℝ => q (z + (t : ℂ))) = fun t : ℝ => 4 - (((z - y).re + t) ^ 2 + (z - y).im ^ 2) :=
        funext fun t => by simp [q]; ring
      rw [he]
      exact ((hasDerivAt_const (0 : ℝ) 4).sub ((((hasDerivAt_id (0 : ℝ)).const_add (z - y).re).pow 2).add_const ((z - y).im ^ 2))).congr_deriv (by norm_num)
    have hqz_y : ∀ z, HasDerivAt (fun t : ℝ => q (z + Complex.I * (t : ℂ))) (-2 * (z - y).im) 0 := fun z => by
      have he : (fun t : ℝ => q (z + Complex.I * (t : ℂ))) = fun t : ℝ => 4 - ((z - y).re ^ 2 + ((z - y).im + t) ^ 2) :=
        funext fun t => by simp [q]; ring
      rw [he]
      exact ((hasDerivAt_const (0 : ℝ) 4).sub ((((hasDerivAt_id (0 : ℝ)).const_add (z - y).im).pow 2).const_add ((z - y).re ^ 2))).congr_deriv (by norm_num)
    have hlap_w : dx (dx w) z0 + dy (dy w) z0 ≤ 128 * C0 / (q z0) ^ 4 := by
      have hdxw : ∀ z, 0 < q z → dx w z = 4 * C0 * (z - y).re / (q z) ^ 3 := fun z hz => by
        have hq2 := (hqz_x z).pow 2
        have hdiv := (hasDerivAt_const (0 : ℝ) C0).div hq2 (by dsimp only [Pi.pow_apply]; rw [Complex.ofReal_zero, add_zero]; exact (sq_pos_of_pos hz).ne')
        have hw_d : HasDerivAt (fun t : ℝ => w (z + (t : ℂ))) (4 * C0 * (z - y).re / (q z) ^ 3) 0 :=
          ((hasDerivAt_const (0 : ℝ) 1).add hdiv).congr_deriv (by
            dsimp only [Pi.pow_apply]; rw [Complex.ofReal_zero, add_zero]; norm_num; field_simp [hz.ne']; ring)
        exact hw_d.deriv
      have hdyw : ∀ z, 0 < q z → dy w z = 4 * C0 * (z - y).im / (q z) ^ 3 := fun z hz => by
        have hq2 := (hqz_y z).pow 2
        have hdiv := (hasDerivAt_const (0 : ℝ) C0).div hq2 (by dsimp only [Pi.pow_apply]; rw [Complex.ofReal_zero, mul_zero, add_zero]; exact (sq_pos_of_pos hz).ne')
        have hw_d : HasDerivAt (fun t : ℝ => w (z + Complex.I * (t : ℂ))) (4 * C0 * (z - y).im / (q z) ^ 3) 0 :=
          ((hasDerivAt_const (0 : ℝ) 1).add hdiv).congr_deriv (by
            dsimp only [Pi.pow_apply]; rw [Complex.ofReal_zero, mul_zero, add_zero]; norm_num; field_simp [hz.ne']; ring)
        exact hw_d.deriv
      have hopen : ∀ᶠ z : ℂ in nhds z0, 0 < q z :=
        (isOpen_lt continuous_const (continuous_const.sub (((Complex.continuous_re.comp (continuous_id.sub continuous_const)).pow 2).add
          ((Complex.continuous_im.comp (continuous_id.sub continuous_const)).pow 2)))).mem_nhds hq0.1
      have hdxxw : dx (dx w) z0 = 4 * C0 / (q z0) ^ 3 + 24 * C0 * (z0 - y).re ^ 2 / (q z0) ^ 4 := by
        have hc0 : ContinuousAt (fun t : ℝ => z0 + (t : ℂ)) 0 := by fun_prop
        have hev : (fun t : ℝ => dx w (z0 + (t : ℂ))) =ᶠ[nhds 0]
            fun t : ℝ => 4 * C0 * ((z0 - y).re + t) / (q (z0 + (t : ℂ))) ^ 3 :=
          (hc0.eventually (by simpa using hopen)).mono fun t ht => by
            dsimp only; rw [hdxw _ ht]; simp [Complex.add_re, Complex.sub_re]; ring
        have hn : HasDerivAt (fun t : ℝ => 4 * C0 * ((z0 - y).re + t)) (4 * C0) 0 := by
          simpa using ((hasDerivAt_id 0).const_add (z0 - y).re).const_mul (4 * C0)
        have hq3_ne : (q (z0 + ((0 : ℝ) : ℂ))) ^ 3 ≠ 0 := by
          rw [Complex.ofReal_zero, add_zero]; exact (pow_pos hq0.1 3).ne'
        have hd := ((hn.div ((hqz_x z0).pow 3) hq3_ne).congr_of_eventuallyEq hev).deriv
        change deriv (fun t : ℝ => dx w (z0 + (t : ℂ))) 0 = _
        dsimp only [Pi.pow_apply] at hd
        rw [hd, Complex.ofReal_zero, add_zero]; norm_num; field_simp [hq0.1.ne']; ring
      have hdyyw : dy (dy w) z0 = 4 * C0 / (q z0) ^ 3 + 24 * C0 * (z0 - y).im ^ 2 / (q z0) ^ 4 := by
        have hc0 : ContinuousAt (fun t : ℝ => z0 + Complex.I * (t : ℂ)) 0 := by fun_prop
        have hev : (fun t : ℝ => dy w (z0 + Complex.I * (t : ℂ))) =ᶠ[nhds 0]
            fun t : ℝ => 4 * C0 * ((z0 - y).im + t) / (q (z0 + Complex.I * (t : ℂ))) ^ 3 :=
          (hc0.eventually (by simpa using hopen)).mono fun t ht => by
            dsimp only; rw [hdyw _ ht]; simp [Complex.add_im, Complex.sub_im]; ring
        have hn : HasDerivAt (fun t : ℝ => 4 * C0 * ((z0 - y).im + t)) (4 * C0) 0 := by
          simpa using ((hasDerivAt_id 0).const_add (z0 - y).im).const_mul (4 * C0)
        have hq3_ne : (q (z0 + Complex.I * ((0 : ℝ) : ℂ))) ^ 3 ≠ 0 := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]; exact (pow_pos hq0.1 3).ne'
        have hd := ((hn.div ((hqz_y z0).pow 3) hq3_ne).congr_of_eventuallyEq hev).deriv
        change deriv (fun t : ℝ => dy w (z0 + Complex.I * (t : ℂ))) 0 = _
        dsimp only [Pi.pow_apply] at hd
        rw [hd, Complex.ofReal_zero, mul_zero, add_zero]; norm_num; field_simp [hq0.1.ne']; ring
      rw [hdxxw, hdyyw]
      have hreim : (z0 - y).re ^ 2 + (z0 - y).im ^ 2 = 4 - q z0 := by dsimp [q]; ring
      have hsum : 4 * C0 / (q z0) ^ 3 + 24 * C0 * (z0 - y).re ^ 2 / (q z0) ^ 4 +
          (4 * C0 / (q z0) ^ 3 + 24 * C0 * (z0 - y).im ^ 2 / (q z0) ^ 4) =
          (8 * C0 * q z0 + 24 * C0 * (4 - q z0)) / (q z0) ^ 4 := by
        field_simp [hq0.1.ne']; linear_combination 24 * C0 * hreim
      rw [hsum]
      exact div_le_div_of_nonneg_right (by nlinarith [hq0.1, hq0.2, hC0_pos]) (pow_pos hq0.1 4).le
    have hlap_u := localMin_laplacian_norm_sq hh hok hmin z0
    have hw_gt1 : 1 < w z0 := by dsimp [w]; linarith [div_pos hC0_pos (sq_pos_of_pos hq0.1)]
    have hu_gt_w : w z0 < u z0 := by dsimp [f] at hpos; linarith
    have hlb : s * (w z0 - 1) ^ 2 < 2 * (‖covX U z0‖ ^ 2 + ‖covY U z0‖ ^ 2) + s * (u z0 - 1) * u z0 := by
      have h1 : (w z0 - 1) ^ 2 < (u z0 - 1) * u z0 := by nlinarith only [hw_gt1, hu_gt_w]
      nlinarith only [h1, hs, sq_nonneg ‖covX U z0‖, sq_nonneg ‖covY U z0‖]
    have hsc0 : s * (w z0 - 1) ^ 2 = 256 * C0 / (q z0) ^ 4 := by
      dsimp [w]; field_simp [hq0.1.ne']; dsimp [C0]; field_simp [(by linarith : s ≠ 0)]; ring
    have hpos_rhs : 0 < C0 / (q z0) ^ 4 := div_pos hC0_pos (pow_pos hq0.1 4)
    have h128 : 128 * C0 / (q z0) ^ 4 = 128 * (C0 / (q z0) ^ 4) := by ring
    have h256 : 256 * C0 / (q z0) ^ 4 = 256 * (C0 / (q z0) ^ 4) := by ring
    linarith [hlap_f, hlap_w, hlap_u, hlb, hsc0, h128, h256, hpos_rhs]
  have hwy : w y = 1 + 16 / s := by
    dsimp [w, q]; simp; dsimp [C0]; ring
  have hle : u y ≤ 1 + 16 / s := by dsimp [f] at hf_le_z0 hf_z0_le; linarith
  have : 16 / s ≤ 16 := div_le_self (by norm_num) hs
  linarith

end GeoSlowDecay
