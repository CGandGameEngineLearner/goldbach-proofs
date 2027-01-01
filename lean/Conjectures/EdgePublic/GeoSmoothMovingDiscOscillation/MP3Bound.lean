import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP3Fpm

open MeasureTheory Filter Topology
open scoped Classical

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- On `ball 0 R`, any smooth function `g` with `dx g = a₁`, `dy g = a₂` satisfies the
    radial FTC bound `|g w - g 0| ≤ ‖w‖ * (M₁ + M₂)` whenever `|a₁|, |a₂| ≤ M₁, M₂` on `ball 0 R`. -/
lemma ball_osc_from_grad {R M₁ M₂ : ℝ} (_hR : 0 < R) {g a₁ a₂ : ℂ → ℝ}
    (hg : ContDiff ℝ smTop g)
    (hdx : ∀ w ∈ Metric.ball (0 : ℂ) R, dx g w = a₁ w)
    (hdy : ∀ w ∈ Metric.ball (0 : ℂ) R, dy g w = a₂ w)
    (hb1 : ∀ w ∈ Metric.ball (0 : ℂ) R, |a₁ w| ≤ M₁)
    (hb2 : ∀ w ∈ Metric.ball (0 : ℂ) R, |a₂ w| ≤ M₂)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    |g w - g 0| ≤ ‖w‖ * (M₁ + M₂) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * w ∈ Metric.ball (0 : ℂ) R := fun t ht => by
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_of_nonneg ht.1] at hw ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) ht.2) hw
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => g ((s : ℂ) * w)) (a₁ ((t : ℂ) * w) * w.re + a₂ ((t : ℂ) * w) * w.im) t := fun t ht => by
    have hfd := (hg.differentiable smTop_ne_zero ((t : ℂ) * w)).hasFDerivAt
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    have hcomp := hfd.comp_hasDerivAt t hlin
    have hval : fderiv ℝ g ((t : ℂ) * w) w = a₁ ((t : ℂ) * w) * w.re + a₂ ((t : ℂ) * w) * w.im := by
      have hv : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
      calc fderiv ℝ g ((t : ℂ) * w) w
          = fderiv ℝ g ((t : ℂ) * w) (w.re • (1 : ℂ) + w.im • Complex.I) := by rw [← hv]
        _ = w.re * fderiv ℝ g ((t : ℂ) * w) 1 + w.im * fderiv ℝ g ((t : ℂ) * w) Complex.I := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = a₁ ((t : ℂ) * w) * w.re + a₂ ((t : ℂ) * w) * w.im := by
            rw [← dx_eq_fderiv (hg.differentiable smTop_ne_zero _),
                ← dy_eq_fderiv (hg.differentiable smTop_ne_zero _),
                hdx _ (hseg t ht), hdy _ (hseg t ht)]; ring
    exact hcomp.congr_deriv hval
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖a₁ ((t : ℂ) * w) * w.re + a₂ ((t : ℂ) * w) * w.im‖ ≤ ‖w‖ * (M₁ + M₂) := fun t ht => by
    rw [Real.norm_eq_abs]
    calc |a₁ ((t : ℂ) * w) * w.re + a₂ ((t : ℂ) * w) * w.im|
        ≤ |a₁ ((t : ℂ) * w)| * |w.re| + |a₂ ((t : ℂ) * w)| * |w.im| := by
          have := abs_add_le (a₁ ((t : ℂ) * w) * w.re) (a₂ ((t : ℂ) * w) * w.im)
          rwa [abs_mul, abs_mul] at this
      _ ≤ M₁ * ‖w‖ + M₂ * ‖w‖ := add_le_add (mul_le_mul (hb1 _ (hseg t ht)) (Complex.abs_re_le_norm w) (abs_nonneg _) ((abs_nonneg _).trans (hb1 _ (hseg t ht))))
            (mul_le_mul (hb2 _ (hseg t ht)) (Complex.abs_im_le_norm w) (abs_nonneg _) ((abs_nonneg _).trans (hb2 _ (hseg t ht))))
      _ = ‖w‖ * (M₁ + M₂) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => g ((s : ℂ) * w))
    (f' := fun t : ℝ => a₁ ((t : ℂ) * w) * w.re + a₂ ((t : ℂ) * w) * w.im)
    (fun t ht => (hder t ht).hasDerivWithinAt)
    (fun t ht => hbd t ht)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
  simpa [Real.norm_eq_abs, h10] using hmvt

/-- Helper: `log ‖w‖` satisfies `|log ‖1 + z‖| ≤ 2 ‖z‖` for `‖z‖ ≤ 1 / 2`. -/
lemma abs_log_norm_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |Real.log ‖(1 : ℂ) + z‖| ≤ 2 * ‖z‖ := by
  have hlo : 1 / 2 ≤ ‖(1 : ℂ) + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z); simp only [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith only [this, hz]
  have hhi : ‖(1 : ℂ) + z‖ ≤ 1 + ‖z‖ := (norm_add_le _ _).trans (by simp)
  have hpos : 0 < ‖(1 : ℂ) + z‖ := by linarith only [hlo]
  rw [abs_le]; constructor
  · have h1 : Real.log (1 - ‖z‖) ≤ Real.log ‖(1 : ℂ) + z‖ :=
      Real.log_le_log (by linarith only [hz]) (by
        have := norm_sub_norm_le (1 : ℂ) (-z); simp only [norm_one, norm_neg, sub_neg_eq_add] at this
        linarith only [this])
    have h2 : -2 * ‖z‖ ≤ Real.log (1 - ‖z‖) := by
      rw [Real.le_log_iff_exp_le (by linarith only [hz])]
      calc Real.exp (-2 * ‖z‖)
          = (Real.exp (2 * ‖z‖))⁻¹ := by rw [show (-2 : ℝ) * ‖z‖ = -(2 * ‖z‖) by ring, Real.exp_neg]
        _ ≤ (1 + 2 * ‖z‖)⁻¹ := inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp (2 * ‖z‖)])
        _ ≤ 1 - ‖z‖ := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]
            nlinarith only [hz, norm_nonneg z]
    linarith only [h1, h2]
  · calc Real.log ‖(1 : ℂ) + z‖ ≤ Real.log (1 + ‖z‖) := Real.log_le_log hpos hhi
      _ ≤ ‖z‖ := by linarith only [Real.log_le_sub_one_of_pos (by linarith only [norm_nonneg z] : 0 < 1 + ‖z‖)]
      _ ≤ 2 * ‖z‖ := by linarith only [norm_nonneg z]

private lemma dx_sub_ {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dx (fun w => f w - g w) z = dx f z - dx g z :=
  deriv_sub (hasDerivAt_x_comp (hf z)).differentiableAt (hasDerivAt_x_comp (hg z)).differentiableAt

private lemma dy_sub_ {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dy (fun w => f w - g w) z = dy f z - dy g z :=
  deriv_sub (hasDerivAt_y_comp (hf z)).differentiableAt (hasDerivAt_y_comp (hg z)).differentiableAt

private lemma ball_ae_eq_cb (r : ℝ) : Metric.ball (0 : ℂ) r =ᵐ[volume] Metric.closedBall (0 : ℂ) r := by
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  · have heq : Metric.closedBall (0 : ℂ) r \ Metric.ball (0 : ℂ) r = Metric.sphere (0 : ℂ) r := by
      ext z; simp [le_antisymm_iff]
    rw [heq]; exact MeasureTheory.Measure.addHaar_sphere volume (0 : ℂ) r

/-- Integration by parts on `ball 0 (1/4)`: for smooth `v` and smooth `φ` with
    `tsupport φ ⊆ closedBall 0 (1/4)`, `∫_{ball 0 (1/4)} v * (Δ φ) = ∫_{ball 0 (1/4)} (Δ v) * φ`. -/
lemma integral_mul_lap_eq {v φ : ℂ → ℝ} (hv : ContDiff ℝ smTop v)
    (hφ : ContDiff ℝ smTop φ) (hsupp : tsupport φ ⊆ Metric.closedBall (0 : ℂ) (1 / 4)) :
    ∫ w in Metric.ball (0 : ℂ) (1 / 4), v w * (dx (dx φ) w + dy (dy φ) w) =
      ∫ w in Metric.ball (0 : ℂ) (1 / 4), (dx (dx v) w + dy (dy v) w) * φ w := by
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4))
      (subset_tsupport φ |>.trans hsupp)
  have hcs_x : HasCompactSupport (dx φ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4)) fun w hw => by
      by_contra hn
      have hnb : (tsupport φ)ᶜ ∈ 𝓝 w := (isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hn (hsupp h))
      have hev : φ =ᶠ[𝓝 w] fun _ => 0 := Filter.eventually_of_mem hnb fun z hz => by
        by_contra h0; exact hz (subset_tsupport φ h0)
      have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      exact hw (by dsimp only [dx]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev htx)).trans (deriv_const 0 0))
  have hcs_y : HasCompactSupport (dy φ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4)) fun w hw => by
      by_contra hn
      have hnb : (tsupport φ)ᶜ ∈ 𝓝 w := (isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hn (hsupp h))
      have hev : φ =ᶠ[𝓝 w] fun _ => 0 := Filter.eventually_of_mem hnb fun z hz => by
        by_contra h0; exact hz (subset_tsupport φ h0)
      have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      exact hw (by dsimp only [dy]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev hty)).trans (deriv_const 0 0))
  let χ : ℂ → ℝ := radCut (9 / 32) (5 / 16)
  have hχ_cd : ContDiff ℝ smTop χ := contDiff_radCut (9 / 32) (5 / 16)
  have hχ_cs : HasCompactSupport χ := hasCompactSupport_radCut (by norm_num) (by norm_num)
  let v' : ℂ → ℝ := fun w => χ w * v w
  have hv'_cd : ContDiff ℝ smTop v' := hχ_cd.mul hv
  have hv'_cs : HasCompactSupport v' := hχ_cs.mul_right
  have hv'_eq : ∀ w ∈ Metric.ball (0 : ℂ) (9 / 32), v' w = v w := fun w hw => by
    dsimp [v', χ]; rw [radCut_one_of_le (by norm_num) (by norm_num) (by simpa [Metric.mem_ball] using hw : ‖w‖ < 9 / 32).le, one_mul]
  have hsupp_all : ∀ (f : ℂ → ℝ), (∀ w, w ∉ Metric.closedBall (0 : ℂ) (1 / 4) → f w = 0) →
      ∫ w in Metric.ball (0 : ℂ) (1 / 4), v w * f w = ∫ w : ℂ, v' w * f w := fun f hf => by
    have h1 : ∫ w in Metric.ball (0 : ℂ) (1 / 4), v w * f w = ∫ w in Metric.closedBall (0 : ℂ) (1 / 4), v w * f w := by
      rw [MeasureTheory.setIntegral_congr_set (ball_ae_eq_cb (1 / 4))]
    rw [h1, setIntegral_congr_fun measurableSet_closedBall fun w hw => by
      have hm : w ∈ Metric.ball (0 : ℂ) (9 / 32) := by
        simp only [Metric.mem_ball, dist_zero_right]
        have : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hw
        linarith only [this]
      rw [← hv'_eq w hm]]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hf w hw, mul_zero]
  have hφxx_z : ∀ w, w ∉ Metric.closedBall (0 : ℂ) (1 / 4) → dx (dx φ) w = 0 := fun w hw => by
    have hnb : (Metric.closedBall (0 : ℂ) (1 / 4))ᶜ ∈ 𝓝 w := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw
    have hev : dx φ =ᶠ[𝓝 w] fun _ => 0 := Filter.eventually_of_mem hnb fun z hz => by
      have hnb2 : (tsupport φ)ᶜ ∈ 𝓝 z := (isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hz (hsupp h))
      have hev2 : φ =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem hnb2 fun q hq => by by_contra hq0; exact hq (subset_tsupport φ hq0)
      have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      dsimp only [dx]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev2 htx)).trans (deriv_const 0 0)
    have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    dsimp only [dx]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev htx)).trans (deriv_const 0 0)
  have hφyy_z : ∀ w, w ∉ Metric.closedBall (0 : ℂ) (1 / 4) → dy (dy φ) w = 0 := fun w hw => by
    have hnb : (Metric.closedBall (0 : ℂ) (1 / 4))ᶜ ∈ 𝓝 w := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw
    have hev : dy φ =ᶠ[𝓝 w] fun _ => 0 := Filter.eventually_of_mem hnb fun z hz => by
      have hnb2 : (tsupport φ)ᶜ ∈ 𝓝 z := (isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hz (hsupp h))
      have hev2 : φ =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem hnb2 fun q hq => by by_contra hq0; exact hq (subset_tsupport φ hq0)
      have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      dsimp only [dy]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev2 hty)).trans (deriv_const 0 0)
    have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    dsimp only [dy]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev hty)).trans (deriv_const 0 0)
  rw [hsupp_all (fun w => dx (dx φ) w + dy (dy φ) w) fun w hw => by rw [hφxx_z w hw, hφyy_z w hw, add_zero]]
  have hI1 : Integrable (fun w => v' w * dx (dx φ) w) :=
    (hv'_cd.continuous.mul (contDiff_dx (contDiff_dx hφ)).continuous).integrable_of_hasCompactSupport hv'_cs.mul_right
  have hI2 : Integrable (fun w => v' w * dy (dy φ) w) :=
    (hv'_cd.continuous.mul (contDiff_dy (contDiff_dy hφ)).continuous).integrable_of_hasCompactSupport hv'_cs.mul_right
  have hI3 : Integrable (fun w => dx (dx v') w * φ w) :=
    ((contDiff_dx (contDiff_dx hv'_cd)).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have hI4 : Integrable (fun w => dy (dy v') w * φ w) :=
    ((contDiff_dy (contDiff_dy hv'_cd)).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have heq_s : (fun w => v' w * (dx (dx φ) w + dy (dy φ) w)) = fun w => v' w * dx (dx φ) w + v' w * dy (dy φ) w :=
    funext fun w => by ring
  have hix : ∫ w : ℂ, dx v' w * dx φ w = -∫ w : ℂ, dx (dx v') w * φ w := by
    have h := ibp_x_univ hφ (contDiff_dx hv'_cd) hcs
    have h1 : ∫ w : ℂ, dx v' w * dx φ w = ∫ w : ℂ, dx φ w * dx v' w := congrArg (integral volume) (funext fun w => mul_comm _ _)
    have h2 : ∫ w : ℂ, dx (dx v') w * φ w = ∫ w : ℂ, φ w * dx (dx v') w := congrArg (integral volume) (funext fun w => mul_comm _ _)
    linarith only [h, h1, h2]
  have hiy : ∫ w : ℂ, dy v' w * dy φ w = -∫ w : ℂ, dy (dy v') w * φ w := by
    have h := ibp_y_univ hφ (contDiff_dy hv'_cd) hcs
    have h1 : ∫ w : ℂ, dy v' w * dy φ w = ∫ w : ℂ, dy φ w * dy v' w := congrArg (integral volume) (funext fun w => mul_comm _ _)
    have h2 : ∫ w : ℂ, dy (dy v') w * φ w = ∫ w : ℂ, φ w * dy (dy v') w := congrArg (integral volume) (funext fun w => mul_comm _ _)
    linarith only [h, h1, h2]
  rw [heq_s, integral_add hI1 hI2,
      ibp_x_univ hv'_cd (contDiff_dx hφ) hv'_cs,
      ibp_y_univ hv'_cd (contDiff_dy hφ) hv'_cs,
      hix, hiy, neg_neg, neg_neg, ← integral_add hI3 hI4,
      MeasureTheory.setIntegral_congr_set (ball_ae_eq_cb (1 / 4)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        have hφ0 : φ w = 0 := by by_contra h0; exact hw (hsupp (subset_tsupport φ h0))
        simp [hφ0]]
  refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
  have hmem : w ∈ Metric.ball (0 : ℂ) (9 / 32) := by
    simp only [Metric.mem_ball, dist_zero_right]
    have : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hw
    linarith only [this]
  have hdx_eq : dx v' =ᶠ[𝓝 w] dx v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun z hz => by
    have hnbz : v' =ᶠ[𝓝 z] v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hv'_eq
    have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    dsimp only [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hnbz htx)
  have hdy_eq : dy v' =ᶠ[𝓝 w] dy v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun z hz => by
    have hnbz : v' =ᶠ[𝓝 z] v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hv'_eq
    have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    dsimp only [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hnbz hty)
  have hxx : dx (dx v') w = dx (dx v) w := by
    have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    dsimp only [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hdx_eq htx)
  have hyy : dy (dy v') w = dy (dy v) w := by
    have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    dsimp only [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hdy_eq hty)
  rw [hxx, hyy]; ring

private lemma mp3_holom_vu_L1 {Fp Fm Wp Wm : ℂ → ℂ} {P_g : ℂ → ℂ} {us edens : ℂ → ℝ}
    {K_W K_A K_p K_pp c₁ K_v Q E_bd m M_D ζ : ℝ}
    (hQ : 4 ≤ Q) (hMD_nn : 0 ≤ M_D) (hm_def : m = Real.exp (M_D / 2))
    (hζ_def : ζ = Real.exp M_D * E_bd / Q) (hζ : ζ ≤ c₁)
    (hKW_pos : 0 < K_W) (hKA_def : K_A = (1 / (Real.pi * (1 / 32) ^ 2)) * (Real.exp 2 * (Real.pi * (3 / 8) ^ 2) + K_W))
    (hKp_def : K_p = K_W * K_A + Real.exp 2 * K_W + 4)
    (hKpp_def : K_pp = (1 / (Real.pi * (1 / 32) ^ 2)) * K_p)
    (hc1_def : c₁ = 1 / (2 * K_pp))
    (hKv_def : K_v = 2 * Real.exp 2 * K_W + 2 * K_pp)
    (hE_pos : 0 ≤ E_bd)
    (hFp_cd : ContDiff ℝ smTop Fp) (hFm_cd : ContDiff ℝ smTop Fm)
    (hWp_cd : ContDiff ℝ smTop Wp) (hWm_cd : ContDiff ℝ smTop Wm)
    (hus_cd : ContDiff ℝ smTop us) (hedens_cd : Continuous edens)
    (hedens_nn : ∀ q, 0 ≤ edens q)
    (hFp_ub : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖Fp w‖ ≤ Real.exp (us w))
    (hFm_ub : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖Fm w‖ ≤ Real.exp (-us w))
    (hus_bd : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), |us w| ≤ M_D / 2 + 2)
    (hFpFm_eq : ∀ w, Fp w * Fm w = ((ampCut (‖P_g w‖ ^ 2) ^ 2 : ℝ) : ℂ))
    (hff_dom : ∀ q, Q ^ 2 * (1 - ‖P_g q‖ ^ 2) ^ 2 ≤ edens q)
    (hedens_int : ∫ w in Metric.ball (0 : ℂ) (1 / 2), edens w ≤ E_bd)
    (hWp_L1 : ∫ w in Metric.ball (0 : ℂ) (1 / 2), ‖Wp w‖ ≤ K_W * m * E_bd / Q)
    (hWm_L1 : ∫ w in Metric.ball (0 : ℂ) (1 / 2), ‖Wm w‖ ≤ K_W * m * E_bd / Q)
    (hAp_cr : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 8),
      deriv (fun t : ℝ => (Fp - Wp) (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => (Fp - Wp) (w + Complex.I * (t : ℂ))) 0 = 0)
    (hAm_cr : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 8),
      deriv (fun t : ℝ => (Fm - Wm) (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => (Fm - Wm) (w + Complex.I * (t : ℂ))) 0 = 0) :
    (∀ w ∈ Metric.ball (0 : ℂ) (5 / 16), Fp w - Wp w ≠ 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) (5 / 16),
      dx (dx (fun z => Real.log ‖Fp z - Wp z‖)) w + dy (dy (fun z => Real.log ‖Fp z - Wp z‖)) w = 0) ∧
    (∫ w in Metric.ball (0 : ℂ) (1 / 4), |Real.log ‖Fp w - Wp w‖ - us w| ≤ K_v * ζ) := by
  let Ap : ℂ → ℂ := fun w => Fp w - Wp w
  let Am : ℂ → ℂ := fun w => Fm w - Wm w
  have hAp_cd : ContDiff ℝ smTop Ap := hFp_cd.sub hWp_cd
  have hAm_cd : ContDiff ℝ smTop Am := hFm_cd.sub hWm_cd
  have hm_pos : 0 < m := by rw [hm_def]; exact Real.exp_pos _
  have hm_sq : m ^ 2 = Real.exp M_D := by rw [hm_def, ← Real.exp_nat_mul]; congr 1; ring
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hKA_pos : 0 < K_A := by rw [hKA_def]; positivity
  have hKp_pos : 0 < K_p := by rw [hKp_def]; positivity
  have hKpp_pos : 0 < K_pp := by rw [hKpp_def]; positivity
  have hζ_nn : 0 ≤ ζ := by rw [hζ_def]; positivity
  have hζ_le1 : ζ ≤ 1 := by
    have hKp_ge : 4 ≤ K_p := by rw [hKp_def]; linarith only [show 0 ≤ K_W * K_A + Real.exp 2 * K_W by positivity]
    have hKpp_ge : 1 ≤ K_pp := by
      rw [hKpp_def, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith only [hKp_ge, Real.pi_le_four]
    exact hζ.trans (by rw [hc1_def, div_le_one (by positivity)]; linarith only [hKpp_ge])
  have hEQ_le : E_bd / Q ≤ ζ := by
    rw [hζ_def, mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp hMD_nn)
  have hEQ_le1 : E_bd / Q ≤ 1 := hEQ_le.trans hζ_le1
  have hFp_bd : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖Fp w‖ ≤ Real.exp 2 * m := fun w hw =>
    (hFp_ub w hw).trans (by rw [hm_def, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hus_bd w hw)).2]))
  have hFm_bd : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖Fm w‖ ≤ Real.exp 2 * m := fun w hw =>
    (hFm_ub w hw).trans (by rw [hm_def, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hus_bd w hw)).1]))
  have hA_bd : ∀ w ∈ Metric.ball (0 : ℂ) (11 / 32), ‖Ap w‖ ≤ K_A * m ∧ ‖Am w‖ ≤ K_A * m := fun w hw => by
    have hsub_w : Metric.closedBall w (1 / 32) ⊆ Metric.ball (0 : ℂ) (3 / 8) := fun q hq => by
      simp only [Metric.mem_ball, dist_zero_right]
      have h1 : ‖w‖ < 11 / 32 := by simpa [Metric.mem_ball] using hw
      have h2 : ‖q - w‖ ≤ 1 / 32 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
      calc ‖q‖ = ‖w + (q - w)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖q - w‖ := norm_add_le _ _
        _ < 3 / 8 := by linarith only [h1, h2]
    have hmvp_one : ∀ (F W : ℂ → ℂ), ContDiff ℝ smTop F → ContDiff ℝ smTop W →
        (∀ q ∈ Metric.ball (0 : ℂ) (3 / 8),
          deriv (fun t : ℝ => (F - W) (q + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => (F - W) (q + Complex.I * (t : ℂ))) 0 = 0) →
        (∀ q ∈ Metric.ball (0 : ℂ) (1 / 2), ‖F q‖ ≤ Real.exp 2 * m) →
        (∫ q in Metric.ball (0 : ℂ) (1 / 2), ‖W q‖ ≤ K_W * m * E_bd / Q) →
        ‖F w - W w‖ ≤ K_A * m := fun F W hF hW hcr hFb hWL1 => by
      have hm := holom_disc_mvp (R := 3 / 8) (ρ := 1 / 32) (hF.sub hW) hcr (by norm_num) hsub_w
      have hI1 : IntegrableOn (fun q => ‖F q‖) (Metric.ball (0 : ℂ) (3 / 8)) :=
        (hF.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 (3 / 8))).mono_set Metric.ball_subset_closedBall
      have hI2 : IntegrableOn (fun q => ‖W q‖) (Metric.ball (0 : ℂ) (3 / 8)) :=
        (hW.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 (3 / 8))).mono_set Metric.ball_subset_closedBall
      have hvol : (volume (Metric.ball (0 : ℂ) (3 / 8))).toReal = Real.pi * (3 / 8) ^ 2 := by
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal]
        change (3 / 8 : ℝ) ^ 2 * Real.pi = Real.pi * (3 / 8) ^ 2; ring
      have hsum : ∫ q in Metric.ball w (1 / 32), ‖F q - W q‖ ≤ Real.exp 2 * m * (Real.pi * (3 / 8) ^ 2) + K_W * m := by
        calc _ ≤ ∫ q in Metric.ball w (1 / 32), (‖F q‖ + ‖W q‖) :=
              setIntegral_mono_on (((hF.sub hW).continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall w (1 / 32))).mono_set Metric.ball_subset_closedBall)
                ((hI1.add hI2).mono_set (Metric.ball_subset_closedBall.trans hsub_w)) measurableSet_ball fun q _ => norm_sub_le _ _
          _ ≤ ∫ q in Metric.ball (0 : ℂ) (3 / 8), (‖F q‖ + ‖W q‖) :=
              setIntegral_mono_set (hI1.add hI2) (Filter.Eventually.of_forall fun _ => by positivity)
                (Filter.Eventually.of_forall (Metric.ball_subset_closedBall.trans hsub_w))
          _ = (∫ q in Metric.ball (0 : ℂ) (3 / 8), ‖F q‖) + ∫ q in Metric.ball (0 : ℂ) (3 / 8), ‖W q‖ := integral_add hI1 hI2
          _ ≤ Real.exp 2 * m * (Real.pi * (3 / 8) ^ 2) + K_W * m * E_bd / Q := add_le_add
              ((setIntegral_mono_on hI1 (integrableOn_const (measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := 3 / 8)).ne)
                measurableSet_ball fun q hq => hFb q (Metric.ball_subset_ball (by norm_num) hq)).trans_eq
                (by rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]; ring))
              ((setIntegral_mono_set (hW.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2)) |>.mono_set Metric.ball_subset_closedBall)
                (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (Filter.Eventually.of_forall (Metric.ball_subset_ball (by norm_num)))).trans hWL1)
          _ ≤ Real.exp 2 * m * (Real.pi * (3 / 8) ^ 2) + K_W * m := by
              rw [show K_W * m * E_bd / Q = K_W * m * (E_bd / Q) by ring]
              linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ K_W * m) hEQ_le1]
      exact hm.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [hKA_def]; ring))
    exact ⟨hmvp_one Fp Wp hFp_cd hWp_cd hAp_cr hFp_bd hWp_L1,
           hmvp_one Fm Wm hFm_cd hWm_cd hAm_cr hFm_bd hWm_L1⟩
  have hprod_cr : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 8),
      deriv (fun t : ℝ => (Ap (w + (t : ℂ)) * Am (w + (t : ℂ)) - 1)) 0 +
        Complex.I * deriv (fun t : ℝ => (Ap (w + Complex.I * (t : ℂ)) * Am (w + Complex.I * (t : ℂ)) - 1)) 0 = 0 := fun w hw => by
    have hpx : HasDerivAt (fun t : ℝ => Ap (w + (t : ℂ))) (deriv (fun t : ℝ => Ap (w + (t : ℂ))) 0) 0 :=
      ((hAp_cd.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero (0 : ℝ)).hasDerivAt
    have hmx : HasDerivAt (fun t : ℝ => Am (w + (t : ℂ))) (deriv (fun t : ℝ => Am (w + (t : ℂ))) 0) 0 :=
      ((hAm_cd.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero (0 : ℝ)).hasDerivAt
    have hpy : HasDerivAt (fun t : ℝ => Ap (w + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => Ap (w + Complex.I * (t : ℂ))) 0) 0 :=
      ((hAp_cd.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero (0 : ℝ)).hasDerivAt
    have hmy : HasDerivAt (fun t : ℝ => Am (w + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => Am (w + Complex.I * (t : ℂ))) 0) 0 :=
      ((hAm_cd.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero (0 : ℝ)).hasDerivAt
    have hpxm : HasDerivAt (fun t : ℝ => Ap (w + (t : ℂ)) * Am (w + (t : ℂ)) - 1)
        (deriv (fun t : ℝ => Ap (w + (t : ℂ))) 0 * Am w + Ap w * deriv (fun t : ℝ => Am (w + (t : ℂ))) 0) 0 :=
      ((hpx.mul hmx).sub_const 1).congr_deriv (by simp only [Complex.ofReal_zero, add_zero])
    have hpym : HasDerivAt (fun t : ℝ => Ap (w + Complex.I * (t : ℂ)) * Am (w + Complex.I * (t : ℂ)) - 1)
        (deriv (fun t : ℝ => Ap (w + Complex.I * (t : ℂ))) 0 * Am w + Ap w * deriv (fun t : ℝ => Am (w + Complex.I * (t : ℂ))) 0) 0 :=
      ((hpy.mul hmy).sub_const 1).congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero])
    rw [hpxm.deriv, hpym.deriv]
    have h1 := hAp_cr w hw; have h2 := hAm_cr w hw
    change deriv (fun t : ℝ => Ap (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => Ap (w + Complex.I * (t : ℂ))) 0 = 0 at h1
    change deriv (fun t : ℝ => Am (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => Am (w + Complex.I * (t : ℂ))) 0 = 0 at h2
    linear_combination Am w * h1 + Ap w * h2
  have hprod_bd : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 16), ‖Ap w * Am w - 1‖ ≤ K_pp * ζ := fun w hw => by
    have hsub_w : Metric.closedBall w (1 / 32) ⊆ Metric.ball (0 : ℂ) (11 / 32) := fun q hq => by
      simp only [Metric.mem_ball, dist_zero_right]
      have h1 : ‖w‖ < 5 / 16 := by simpa [Metric.mem_ball] using hw
      have h2 : ‖q - w‖ ≤ 1 / 32 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
      calc ‖q‖ = ‖w + (q - w)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖q - w‖ := norm_add_le _ _
        _ < 11 / 32 := by linarith only [h1, h2]
    have hm := holom_disc_mvp (h := fun q => Ap q * Am q - 1) (R := 11 / 32) (ρ := 1 / 32)
      ((hAp_cd.mul hAm_cd).sub contDiff_const) (fun q hq => hprod_cr q (Metric.ball_subset_ball (by norm_num : (11 / 32 : ℝ) ≤ 3 / 8) hq))
      (by norm_num) hsub_w
    have hI_dom : IntegrableOn (fun q => K_A * m * ‖Wp q‖ + Real.exp 2 * m * ‖Wm q‖ + 4 * edens q / Q) (Metric.ball (0 : ℂ) (1 / 2)) :=
      (((hWp_cd.continuous.norm.const_mul _).add (hWm_cd.continuous.norm.const_mul _)).add
        ((hedens_cd.const_mul _).div_const _)).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))
        |>.mono_set Metric.ball_subset_closedBall
    have hpt_p : ∀ q ∈ Metric.ball w (1 / 32), ‖Ap q * Am q - 1‖ ≤ K_A * m * ‖Wp q‖ + Real.exp 2 * m * ‖Wm q‖ + 4 * edens q / Q := fun q hq => by
      have hq11 : q ∈ Metric.ball (0 : ℂ) (11 / 32) := hsub_w (Metric.ball_subset_closedBall hq)
      have hq12 : q ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.ball_subset_ball (by norm_num) hq11
      have hid : Ap q * Am q - 1 = (Fp q * Fm q - 1) - Wp q * Am q - Fp q * Wm q := by dsimp [Ap, Am]; ring
      have hff : ‖Fp q * Fm q - 1‖ ≤ 4 * edens q / Q := by
        rw [hFpFm_eq q, show ((ampCut (‖P_g q‖ ^ 2) ^ 2 : ℝ) : ℂ) - 1 = ((ampCut (‖P_g q‖ ^ 2) ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs]
        have hac := ampCut_mem_Icc (‖P_g q‖ ^ 2)
        have hle0 : ampCut (‖P_g q‖ ^ 2) ^ 2 - 1 ≤ 0 := by nlinarith only [hac.1, hac.2]
        rw [abs_of_nonpos hle0, neg_sub]
        by_cases h4 : 1 / 4 ≤ ‖P_g q‖ ^ 2
        · rw [ampCut_one_of_ge h4]; norm_num; exact div_nonneg (mul_nonneg (by norm_num) (hedens_nn q)) hQ_pos.le
        · have h12' : 3 / 4 ≤ 1 - ‖P_g q‖ ^ 2 := by linarith only [not_le.mp h4]
          have h1 : 1 - ampCut (‖P_g q‖ ^ 2) ^ 2 ≤ 1 := by nlinarith only [hac.1]
          have h2 : 1 ≤ 4 * (Q ^ 2 * (1 - ‖P_g q‖ ^ 2) ^ 2) / Q := by
            rw [le_div_iff₀ hQ_pos]
            have hsq : (9 / 16 : ℝ) ≤ (1 - ‖P_g q‖ ^ 2) ^ 2 := by nlinarith only [h12']
            nlinarith only [hsq, hQ]
          exact h1.trans (h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hff_dom q) (by norm_num)) hQ_pos.le))
      rw [hid]
      calc ‖(Fp q * Fm q - 1) - Wp q * Am q - Fp q * Wm q‖
          ≤ ‖Fp q * Fm q - 1‖ + ‖Wp q * Am q‖ + ‖Fp q * Wm q‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ 4 * edens q / Q + ‖Wp q‖ * (K_A * m) + (Real.exp 2 * m) * ‖Wm q‖ := by
            rw [norm_mul, norm_mul]
            exact add_le_add (add_le_add hff (mul_le_mul_of_nonneg_left (hA_bd q hq11).2 (norm_nonneg _)))
              (mul_le_mul_of_nonneg_right (hFp_bd q hq12) (norm_nonneg _))
        _ = K_A * m * ‖Wp q‖ + Real.exp 2 * m * ‖Wm q‖ + 4 * edens q / Q := by ring
    have hsum : ∫ q in Metric.ball w (1 / 32), ‖Ap q * Am q - 1‖ ≤ K_p * ζ := by
      have hsub12 : Metric.ball w (1 / 32) ⊆ Metric.ball (0 : ℂ) (1 / 2) :=
        Metric.ball_subset_closedBall.trans (hsub_w.trans (Metric.ball_subset_ball (by norm_num)))
      have hi1 : IntegrableOn (fun q => K_A * m * ‖Wp q‖) (Metric.ball (0 : ℂ) (1 / 2)) :=
        ((hWp_cd.continuous.norm.const_mul _).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set Metric.ball_subset_closedBall
      have hi2 : IntegrableOn (fun q => Real.exp 2 * m * ‖Wm q‖) (Metric.ball (0 : ℂ) (1 / 2)) :=
        ((hWm_cd.continuous.norm.const_mul _).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set Metric.ball_subset_closedBall
      have hi3 : IntegrableOn (fun q => 4 * edens q / Q) (Metric.ball (0 : ℂ) (1 / 2)) :=
        (((hedens_cd.const_mul _).div_const _).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set Metric.ball_subset_closedBall
      calc _ ≤ ∫ q in Metric.ball (0 : ℂ) (1 / 2), (K_A * m * ‖Wp q‖ + Real.exp 2 * m * ‖Wm q‖ + 4 * edens q / Q) :=
            (setIntegral_mono_on ((((hAp_cd.mul hAm_cd).sub contDiff_const).continuous.norm.continuousOn.integrableOn_compact
              (isCompact_closedBall w (1 / 32))).mono_set Metric.ball_subset_closedBall)
              (hI_dom.mono_set hsub12) measurableSet_ball hpt_p).trans
              (setIntegral_mono_set hI_dom (Filter.Eventually.of_forall fun q => by have := hedens_nn q; positivity) (Filter.Eventually.of_forall hsub12))
        _ = K_A * m * (∫ q in Metric.ball (0 : ℂ) (1 / 2), ‖Wp q‖) +
            Real.exp 2 * m * (∫ q in Metric.ball (0 : ℂ) (1 / 2), ‖Wm q‖) +
            4 / Q * (∫ q in Metric.ball (0 : ℂ) (1 / 2), edens q) := by
            have hadd1 := integral_add (f := fun q => K_A * m * ‖Wp q‖ + Real.exp 2 * m * ‖Wm q‖) (g := fun q => 4 * edens q / Q) (hi1.add hi2) hi3
            have hadd2 := integral_add hi1 hi2
            rw [hadd1, hadd2, integral_const_mul, integral_const_mul]
            congr 1; rw [show (fun q : ℂ => 4 * edens q / Q) = fun q => (4 / Q) * edens q from funext fun q => by ring,
                         integral_const_mul]
        _ ≤ K_A * m * (K_W * m * E_bd / Q) + Real.exp 2 * m * (K_W * m * E_bd / Q) + 4 / Q * E_bd := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hWp_L1 (by positivity))
              (mul_le_mul_of_nonneg_left hWm_L1 (by positivity)))
              (mul_le_mul_of_nonneg_left hedens_int (by positivity))
        _ ≤ K_p * ζ := by
            have h1 : K_A * m * (K_W * m * E_bd / Q) = K_W * K_A * ζ := by rw [hζ_def, ← hm_sq]; ring
            have h2 : Real.exp 2 * m * (K_W * m * E_bd / Q) = Real.exp 2 * K_W * ζ := by rw [hζ_def, ← hm_sq]; ring
            have h3 : 4 / Q * E_bd ≤ 4 * ζ := by
              rw [show 4 / Q * E_bd = 4 * (E_bd / Q) by ring]; exact mul_le_mul_of_nonneg_left hEQ_le (by norm_num)
            rw [hKp_def]; linarith only [h1, h2, h3]
    exact hm.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [hKpp_def]; ring))
  have hprod_half : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 16), ‖Ap w * Am w - 1‖ ≤ 1 / 2 := fun w hw =>
    (hprod_bd w hw).trans (by
      calc K_pp * ζ ≤ K_pp * c₁ := mul_le_mul_of_nonneg_left hζ hKpp_pos.le
        _ = 1 / 2 := by rw [hc1_def]; field_simp [hKpp_pos.ne'])
  have hAp_ne : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 16), Ap w ≠ 0 := fun w hw h0 => by
    have := hprod_half w hw; simp [h0] at this; norm_num at this
  have hAm_ne : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 16), Am w ≠ 0 := fun w hw h0 => by
    have := hprod_half w hw; simp [h0] at this; norm_num at this
  have hv_harm : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 16), dx (dx (fun z => Real.log ‖Ap z‖)) w + dy (dy (fun z => Real.log ‖Ap z‖)) w = 0 :=
    harmonic_log_norm_of_dbar_zero hAp_cd hAp_ne (fun w hw => hAp_cr w (Metric.ball_subset_ball (by norm_num) hw))
  have hvu_bd : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 4),
      |Real.log ‖Ap w‖ - us w| ≤ Real.exp 2 * m * (‖Wp w‖ + ‖Wm w‖) + 2 * ‖Ap w * Am w - 1‖ := fun w hw => by
    have hw5 : w ∈ Metric.ball (0 : ℂ) (5 / 16) := Metric.ball_subset_ball (by norm_num) hw
    have hw12 : w ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.ball_subset_ball (by norm_num) hw
    have hu_b := abs_le.mp (hus_bd w hw12)
    have hem_p : Real.exp (us w) ≤ Real.exp 2 * m := by
      rw [hm_def, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hu_b.2])
    have hem_m : Real.exp (-us w) ≤ Real.exp 2 * m := by
      rw [hm_def, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hu_b.1])
    have hub : Real.log ‖Ap w‖ - us w ≤ Real.exp 2 * m * ‖Wp w‖ := by
      have h1 : ‖Ap w‖ ≤ Real.exp (us w) * (1 + Real.exp (-us w) * ‖Wp w‖) :=
        (norm_sub_le _ _).trans ((add_le_add (hFp_ub w hw12) le_rfl).trans_eq
          (by rw [mul_add, mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]))
      have h2 := Real.log_le_log (norm_pos_iff.mpr (hAp_ne w hw5)) h1
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h2
      have h3 : Real.log (1 + Real.exp (-us w) * ‖Wp w‖) ≤ Real.exp (-us w) * ‖Wp w‖ := by
        linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-us w) * ‖Wp w‖)]
      linarith only [h2, h3, mul_le_mul_of_nonneg_right hem_m (norm_nonneg (Wp w))]
    have hlb_m : Real.log ‖Am w‖ + us w ≤ Real.exp 2 * m * ‖Wm w‖ := by
      have h1 : ‖Am w‖ ≤ Real.exp (-us w) * (1 + Real.exp (us w) * ‖Wm w‖) :=
        (norm_sub_le _ _).trans ((add_le_add (hFm_ub w hw12) le_rfl).trans_eq
          (by rw [mul_add, mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]))
      have h2 := Real.log_le_log (norm_pos_iff.mpr (hAm_ne w hw5)) h1
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h2
      have h3 : Real.log (1 + Real.exp (us w) * ‖Wm w‖) ≤ Real.exp (us w) * ‖Wm w‖ := by
        linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (us w) * ‖Wm w‖)]
      linarith only [h2, h3, mul_le_mul_of_nonneg_right hem_p (norm_nonneg (Wm w))]
    have hsum_log : -2 * ‖Ap w * Am w - 1‖ ≤ Real.log ‖Ap w‖ + Real.log ‖Am w‖ := by
      have hl := abs_log_norm_one_add_le (z := Ap w * Am w - 1) (hprod_half w hw5)
      rw [show (1 : ℂ) + (Ap w * Am w - 1) = Ap w * Am w by ring, norm_mul,
          Real.log_mul (norm_pos_iff.mpr (hAp_ne w hw5)).ne' (norm_pos_iff.mpr (hAm_ne w hw5)).ne'] at hl
      linarith only [(abs_le.mp hl).1]
    rw [abs_le]; exact ⟨by linarith only [hlb_m, hsum_log, show 0 ≤ Real.exp 2 * m * ‖Wp w‖ by positivity],
                       by linarith only [hub, show 0 ≤ Real.exp 2 * m * ‖Wm w‖ by positivity, norm_nonneg (Ap w * Am w - 1)]⟩
  refine ⟨hAp_ne, hv_harm, ?_⟩
  have hI_vu : IntegrableOn (fun w => |Real.log ‖Ap w‖ - us w|) (Metric.ball (0 : ℂ) (1 / 4)) := by
    have hv_on : ContinuousOn (fun w => Real.log ‖Ap w‖) (Metric.closedBall (0 : ℂ) (1 / 4)) := fun w hw => by
      have hw5 : w ∈ Metric.ball (0 : ℂ) (5 / 16) := by
        simp only [Metric.mem_ball, dist_zero_right]
        have : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hw
        linarith only [this]
      exact (Real.continuousAt_log (norm_ne_zero_iff.mpr (hAp_ne w hw5))).comp (f := fun x => ‖Ap x‖) hAp_cd.continuous.norm.continuousAt |>.continuousWithinAt
    exact ((hv_on.sub hus_cd.continuous.continuousOn).abs.integrableOn_compact (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hi_p : IntegrableOn (fun w => Real.exp 2 * m * ‖Wp w‖) (Metric.ball (0 : ℂ) (1 / 2)) :=
    ((hWp_cd.continuous.norm.const_mul _).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set Metric.ball_subset_closedBall
  have hi_m : IntegrableOn (fun w => Real.exp 2 * m * ‖Wm w‖) (Metric.ball (0 : ℂ) (1 / 2)) :=
    ((hWm_cd.continuous.norm.const_mul _).continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set Metric.ball_subset_closedBall
  have hi_pr : IntegrableOn (fun w => 2 * ‖Ap w * Am w - 1‖) (Metric.ball (0 : ℂ) (1 / 4)) :=
    ((((hAp_cd.mul hAm_cd).sub contDiff_const).continuous.norm.const_mul _).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hsub12 : Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball (0 : ℂ) (1 / 2) := Metric.ball_subset_ball (by norm_num)
  have hvol4 : (volume (Metric.ball (0 : ℂ) (1 / 4))).toReal = Real.pi * (1 / 4) ^ 2 := by
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal]
    change (1 / 4 : ℝ) ^ 2 * Real.pi = Real.pi * (1 / 4) ^ 2; ring
  have hip4 : IntegrableOn (fun w => Real.exp 2 * m * ‖Wp w‖) (Metric.ball (0 : ℂ) (1 / 4)) := hi_p.mono_set hsub12
  have him4 : IntegrableOn (fun w => Real.exp 2 * m * ‖Wm w‖) (Metric.ball (0 : ℂ) (1 / 4)) := hi_m.mono_set hsub12
  calc _ ≤ ∫ w in Metric.ball (0 : ℂ) (1 / 4), (Real.exp 2 * m * ‖Wp w‖ + Real.exp 2 * m * ‖Wm w‖ + 2 * ‖Ap w * Am w - 1‖) :=
        setIntegral_mono_on hI_vu ((hip4.add him4).add hi_pr) measurableSet_ball fun w hw => (hvu_bd w hw).trans_eq (by ring)
    _ = (∫ w in Metric.ball (0 : ℂ) (1 / 4), Real.exp 2 * m * ‖Wp w‖) +
        (∫ w in Metric.ball (0 : ℂ) (1 / 4), Real.exp 2 * m * ‖Wm w‖) +
        (∫ w in Metric.ball (0 : ℂ) (1 / 4), 2 * ‖Ap w * Am w - 1‖) := by
        have h1 := integral_add (f := fun w => Real.exp 2 * m * ‖Wp w‖ + Real.exp 2 * m * ‖Wm w‖) (g := fun w => 2 * ‖Ap w * Am w - 1‖) (hip4.add him4) hi_pr
        have h2 := integral_add hip4 him4
        linarith only [h1, h2]
    _ ≤ Real.exp 2 * m * (K_W * m * E_bd / Q) + Real.exp 2 * m * (K_W * m * E_bd / Q) +
        2 * K_pp * ζ * (Real.pi * (1 / 4) ^ 2) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact (setIntegral_mono_set hi_p (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hsub12)).trans
            (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hWp_L1 (by positivity))
        · exact (setIntegral_mono_set hi_m (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hsub12)).trans
            (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hWm_L1 (by positivity))
        · exact (setIntegral_mono_on hi_pr
            (integrableOn_const (C := 2 * K_pp * ζ) (measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1 / 4)).ne)
            measurableSet_ball fun w hw => by
              have := hprod_bd w (Metric.ball_subset_ball (by norm_num) hw); linarith only [this]).trans_eq
            (by rw [setIntegral_const, smul_eq_mul, Measure.real, hvol4]; ring)
    _ ≤ K_v * ζ := by
        have h1 : Real.exp 2 * m * (K_W * m * E_bd / Q) = Real.exp 2 * K_W * ζ := by rw [hζ_def, ← hm_sq]; ring
        have hpi : Real.pi * (1 / 4 : ℝ) ^ 2 ≤ 1 := by nlinarith only [Real.pi_le_four]
        have h2 : 2 * K_pp * ζ * (Real.pi * (1 / 4) ^ 2) ≤ 2 * K_pp * ζ :=
          mul_le_of_le_one_right (by positivity) hpi
        rw [hKv_def]; linarith only [h1, h2]

private lemma mp3_ibp_zero {Ap : ℂ → ℂ} {ps ω Bs phis : ℂ → ℝ} {r c₀ : ℝ}
    (hAp_cd : ContDiff ℝ smTop Ap) (hps_cd : ContDiff ℝ smTop ps) (hω_cd : ContDiff ℝ smTop ω)
    (hω_cs : HasCompactSupport ω) (hBs_cd : ContDiff ℝ smTop Bs) (hphis_cd : ContDiff ℝ smTop phis)
    (hphis_supp : tsupport phis ⊆ Metric.closedBall (0 : ℂ) (1 / 4))
    (hAp_ne : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 16), Ap w ≠ 0)
    (hv_harm : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 16),
      dx (dx (fun z => Real.log ‖Ap z‖)) w + dy (dy (fun z => Real.log ‖Ap z‖)) w = 0)
    (hps_d : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), dx ps w = bsA2 ω w ∧ dy ps w = -bsA1 ω w)
    (hω_eq : ∀ w ∈ Metric.ball (0 : ℂ) (7 / 16), ω w = r ^ 2 * Bs w) :
    ∫ w in Metric.ball (0 : ℂ) (1 / 4), Bs w * (dx (dx phis) w + dy (dy phis) w) - (r ^ 2 * Bs w) * phis w =
      ∫ w in Metric.ball (0 : ℂ) (1 / 4), (Real.log ‖Ap w‖ - (ps w - Bs w + c₀)) * (dx (dx phis) w + dy (dy phis) w) := by
  let v : ℂ → ℝ := fun w => Real.log ‖Ap w‖
  have hI_BΔ : IntegrableOn (fun w => Bs w * (dx (dx phis) w + dy (dy phis) w)) (Metric.ball (0 : ℂ) (1 / 4)) :=
    ((hBs_cd.continuous.mul ((contDiff_dx (contDiff_dx hphis_cd)).continuous.add (contDiff_dy (contDiff_dy hphis_cd)).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hI_rBφ : IntegrableOn (fun w => (r ^ 2 * Bs w) * phis w) (Metric.ball (0 : ℂ) (1 / 4)) :=
    (((continuous_const.mul hBs_cd.continuous).mul hphis_cd.continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hI_pΔ : IntegrableOn (fun w => ps w * (dx (dx phis) w + dy (dy phis) w)) (Metric.ball (0 : ℂ) (1 / 4)) :=
    ((hps_cd.continuous.mul ((contDiff_dx (contDiff_dx hphis_cd)).continuous.add (contDiff_dy (contDiff_dy hphis_cd)).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hI_cΔ : IntegrableOn (fun w => c₀ * (dx (dx phis) w + dy (dy phis) w)) (Metric.ball (0 : ℂ) (1 / 4)) :=
    ((continuous_const.mul ((contDiff_dx (contDiff_dx hphis_cd)).continuous.add (contDiff_dy (contDiff_dy hphis_cd)).continuous)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hI_vΔ : IntegrableOn (fun w => v w * (dx (dx phis) w + dy (dy phis) w)) (Metric.ball (0 : ℂ) (1 / 4)) := by
    have hv_on : ContinuousOn v (Metric.closedBall (0 : ℂ) (1 / 4)) := fun w hw => by
      have hw5 : w ∈ Metric.ball (0 : ℂ) (5 / 16) := by
        simp only [Metric.mem_ball, dist_zero_right]
        have : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hw
        linarith only [this]
      exact (Real.continuousAt_log (norm_ne_zero_iff.mpr (hAp_ne w hw5))).comp (f := fun x => ‖Ap x‖) hAp_cd.continuous.norm.continuousAt |>.continuousWithinAt
    exact ((hv_on.mul ((contDiff_dx (contDiff_dx hphis_cd)).continuous.add (contDiff_dy (contDiff_dy hphis_cd)).continuous).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hv_zero : ∫ w in Metric.ball (0 : ℂ) (1 / 4), v w * (dx (dx phis) w + dy (dy phis) w) = 0 := by
    let η : ℂ → ℝ := radCut (17 / 64) (9 / 32)
    let vs : ℂ → ℝ := fun w => if w ∈ Metric.ball (0 : ℂ) (5 / 16) then η w * v w else 0
    have hvs_cd : ContDiff ℝ smTop vs := contDiff_iff_contDiffAt.mpr fun w => by
      by_cases hlt : ‖w‖ < 5 / 16
      · have hm : w ∈ Metric.ball (0 : ℂ) (5 / 16) := by simpa [Metric.mem_ball] using hlt
        have hns_cd : ContDiff ℝ smTop (fun q => (Ap q).re ^ 2 + (Ap q).im ^ 2) :=
          ((Complex.reCLM.contDiff.comp hAp_cd).pow 2).add ((Complex.imCLM.contDiff.comp hAp_cd).pow 2)
        have hpos : (Ap w).re ^ 2 + (Ap w).im ^ 2 ≠ 0 := by
          have : (Ap w).re ^ 2 + (Ap w).im ^ 2 = ‖Ap w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [this]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hAp_ne w hm))
        have hlog_cd : ContDiffAt ℝ smTop (fun q => Real.log ((Ap q).re ^ 2 + (Ap q).im ^ 2) / 2) w :=
          ((Real.contDiffAt_log.mpr hpos).comp w hns_cd.contDiffAt).div_const 2
        have hev : vs =ᶠ[𝓝 w] fun q => η q * (Real.log ((Ap q).re ^ 2 + (Ap q).im ^ 2) / 2) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hm) fun q hq => by
            dsimp [vs, v]; rw [ite_eq_left hq]
            have hns : (Ap q).re ^ 2 + (Ap q).im ^ 2 = ‖Ap q‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            rw [hns, Real.log_pow]; ring
        exact ((contDiff_radCut (17 / 64) (9 / 32)).contDiffAt.mul hlog_cd).congr_of_eventuallyEq hev
      · have hgt : 9 / 32 < ‖w‖ := by linarith only [not_lt.mp hlt]
        have hev : vs =ᶠ[𝓝 w] fun _ => 0 :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (9 / 32 : ℝ))) continuous_norm).mem_nhds hgt) fun q hq => by
            dsimp [vs, η]; split_ifs
            · rw [radCut_zero_of_ge (by norm_num) (by norm_num) hq.le, zero_mul]
            · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hvs_eq : ∀ w ∈ Metric.ball (0 : ℂ) (17 / 64), vs w = v w := fun w hw => by
      dsimp [vs, η]; rw [ite_eq_left (Metric.ball_subset_ball (by norm_num) hw),
        radCut_one_of_le (by norm_num) (by norm_num) (by simpa [Metric.mem_ball] using hw : ‖w‖ < 17 / 64).le, one_mul]
    rw [setIntegral_congr_fun measurableSet_ball fun w hw => by
      rw [← hvs_eq w (Metric.ball_subset_ball (by norm_num) hw)]]
    rw [integral_mul_lap_eq hvs_cd hphis_cd hphis_supp]
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    have hm9 : w ∈ Metric.ball (0 : ℂ) (17 / 64) := Metric.ball_subset_ball (by norm_num) hw
    have hdx_eq : dx vs =ᶠ[𝓝 w] dx v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hm9) fun z hz => by
      have hnbz : vs =ᶠ[𝓝 z] v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hvs_eq
      have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      dsimp [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hnbz htx)
    have hdy_eq : dy vs =ᶠ[𝓝 w] dy v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hm9) fun z hz => by
      have hnbz : vs =ᶠ[𝓝 z] v := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hvs_eq
      have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      dsimp [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hnbz hty)
    have hxx : dx (dx vs) w = dx (dx v) w := by
      have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      dsimp [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hdx_eq htx)
    have hyy : dy (dy vs) w = dy (dy v) w := by
      have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      dsimp [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hdy_eq hty)
    rw [hxx, hyy, hv_harm w (Metric.ball_subset_ball (by norm_num) hw), zero_mul]
  have hp_eq : ∫ w in Metric.ball (0 : ℂ) (1 / 4), ps w * (dx (dx phis) w + dy (dy phis) w) =
      ∫ w in Metric.ball (0 : ℂ) (1 / 4), (r ^ 2 * Bs w) * phis w := by
    rw [integral_mul_lap_eq hps_cd hphis_cd hphis_supp]
    refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
    have hev1 : dx ps =ᶠ[𝓝 w] bsA2 ω := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num) hw)) fun q hq => (hps_d q hq).1
    have hev2 : dy ps =ᶠ[𝓝 w] fun q => -bsA1 ω q := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num) hw)) fun q hq => (hps_d q hq).2
    have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    have hx1 : dx (dx ps) w = dx (bsA2 ω) w := Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev1 htx)
    have hy1 : dy (dy ps) w = -dy (bsA1 ω) w := (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev2 hty)).trans (by dsimp [dy]; exact deriv.neg)
    rw [hx1, hy1, ← sub_eq_add_neg, bsA_curl_eq hω_cd hω_cs w, hω_eq w (Metric.ball_subset_ball (by norm_num) hw)]
  have hc_eq : ∫ w in Metric.ball (0 : ℂ) (1 / 4), c₀ * (dx (dx phis) w + dy (dy phis) w) = 0 := by
    rw [integral_mul_lap_eq contDiff_const hphis_cd hphis_supp]
    refine setIntegral_eq_zero_of_forall_eq_zero fun w _ => ?_
    simp [dx, dy]
  have h1 := integral_sub hI_BΔ hI_rBφ
  have h2 := integral_sub hI_vΔ ((hI_pΔ.sub hI_BΔ).add hI_cΔ)
  have h3 := integral_add (hI_pΔ.sub hI_BΔ) hI_cΔ
  have h4 := integral_sub hI_pΔ hI_BΔ
  dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h3 h4
  have hrew2 : (fun w => (v w - (ps w - Bs w + c₀)) * (dx (dx phis) w + dy (dy phis) w)) =
      fun w => v w * (dx (dx phis) w + dy (dy phis) w) - (ps w * (dx (dx phis) w + dy (dy phis) w) - Bs w * (dx (dx phis) w + dy (dy phis) w) + c₀ * (dx (dx phis) w + dy (dy phis) w)) :=
    funext fun w => by ring
  rw [hrew2, h1, h2, h3, h4, hv_zero, hp_eq, hc_eq]; ring

private lemma mp3_cov_int_ball {r : ℝ} (hr : 0 < r) (z₀ : ℂ) (f : ℂ → ℝ) (ρ : ℝ) :
    ∫ w in Metric.ball (0 : ℂ) ρ, r ^ 2 * f (z₀ + (r : ℂ) * w) = ∫ z in Metric.ball z₀ (r * ρ), f z := by
  have h1 := MeasureTheory.Measure.integral_comp_smul volume (fun q : ℂ => (Metric.ball (0 : ℂ) (r * ρ)).indicator (fun y => f (z₀ + y)) q) r
  simp only [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (pow_pos hr 2)), smul_eq_mul] at h1
  have hpre1 : ∀ w, r • w ∈ Metric.ball (0 : ℂ) (r * ρ) ↔ w ∈ Metric.ball (0 : ℂ) ρ := fun w => by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact ⟨fun h => lt_of_mul_lt_mul_left h hr.le, fun h => mul_lt_mul_of_pos_left h hr⟩
  have hL : (∫ w : ℂ, (Metric.ball (0 : ℂ) (r * ρ)).indicator (fun y => f (z₀ + y)) (r • w)) =
      ∫ w in Metric.ball (0 : ℂ) ρ, f (z₀ + (r : ℂ) * w) := by
    rw [← integral_indicator measurableSet_ball]; congr 1; ext w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) ρ
    · rw [Set.indicator_of_mem ((hpre1 w).mpr hw), Set.indicator_of_mem hw, Complex.real_smul]
    · rw [Set.indicator_of_notMem (mt (hpre1 w).mp hw), Set.indicator_of_notMem hw]
  have hR : (∫ y : ℂ, (Metric.ball (0 : ℂ) (r * ρ)).indicator (fun y => f (z₀ + y)) y) =
      ∫ z in Metric.ball z₀ (r * ρ), f z := by
    rw [integral_indicator measurableSet_ball]
    have hm := measurePreserving_add_left volume z₀
    have hpre2 : (fun y : ℂ => z₀ + y) ⁻¹' Metric.ball z₀ (r * ρ) = Metric.ball (0 : ℂ) (r * ρ) := by
      ext y; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre2, ← hm.setIntegral_preimage_emb (measurableEmbedding_addLeft z₀) f (Metric.ball z₀ (r * ρ))]
  rw [hL, hR] at h1
  rw [integral_const_mul, h1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]

private lemma mp3_hdbar_cd (F : ℂ → ℂ) (hF : ContDiff ℝ smTop F) :
    ContDiff ℝ smTop (fun w => deriv (fun t : ℝ => F (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => F (w + Complex.I * (t : ℂ))) 0) := by
  have hr : ContDiff ℝ smTop (fun w => (F w).re) := Complex.reCLM.contDiff.comp hF
  have hi : ContDiff ℝ smTop (fun w => (F w).im) := Complex.imCLM.contDiff.comp hF
  have heq : (fun w => deriv (fun t : ℝ => F (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => F (w + Complex.I * (t : ℂ))) 0) =
      fun w => ((dx (fun q => (F q).re) w - dy (fun q => (F q).im) w : ℝ) : ℂ) +
        Complex.I * ((dx (fun q => (F q).im) w + dy (fun q => (F q).re) w : ℝ) : ℂ) := funext fun w => by
    have hx : deriv (fun t : ℝ => F (w + (t : ℂ))) 0 = (dx (fun q => (F q).re) w : ℂ) + Complex.I * (dx (fun q => (F q).im) w : ℂ) := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_x_comp (hr.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hr.differentiable smTop_ne_zero w)).symm)
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_x_comp (hi.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hi.differentiable smTop_ne_zero w)).symm)
      have := (h1.add (h2.const_mul Complex.I)).deriv
      exact (show (fun t : ℝ => F (w + (t : ℂ))) = fun t : ℝ => ((F (w + (t : ℂ))).re : ℂ) + Complex.I * ((F (w + (t : ℂ))).im : ℂ) from funext fun _ => by apply Complex.ext <;> simp) ▸ this
    have hy : deriv (fun t : ℝ => F (w + Complex.I * (t : ℂ))) 0 = (dy (fun q => (F q).re) w : ℂ) + Complex.I * (dy (fun q => (F q).im) w : ℂ) := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_y_comp (hr.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hr.differentiable smTop_ne_zero w)).symm)
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_y_comp (hi.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hi.differentiable smTop_ne_zero w)).symm)
      have := (h1.add (h2.const_mul Complex.I)).deriv
      exact (show (fun t : ℝ => F (w + Complex.I * (t : ℂ))) = fun t : ℝ => ((F (w + Complex.I * (t : ℂ))).re : ℂ) + Complex.I * ((F (w + Complex.I * (t : ℂ))).im : ℂ) from funext fun _ => by apply Complex.ext <;> simp) ▸ this
    rw [hx, hy]; apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_dx hr).sub (contDiff_dy hi))).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_dx hi).add (contDiff_dy hr))))

private lemma mp3_cont_cov {U : Field} (hU : okS U) : Continuous (covX U) ∧ Continuous (covY U) :=
  ⟨(contDiff_covX hU).continuous, (contDiff_covY hU).continuous⟩

/-- `MQ4`/`MP3` core estimate: given a smooth minimizer `U` on `Ω` with `closedBall z₀ r ⊆ Ω`,
    `0 < r ≤ 1`, `4 ≤ Q = K r`, `0 ≤ B U ≤ 2 / r²` on `closedBall z₀ r`,
    `M_D = B_max - B_min`, and disc energy `∫_{B(z₀, r/2)} (‖D_A P‖² + K² (1 - ‖P‖²)²) ≤ E_bd`,
    if `ζ := exp(M_D) * E_bd / Q` is small enough (`≤ c₁`), then for every smooth test function
    `φ` supported in `closedBall z₀ (r / 4)`:
    `|∫_{ball z₀ (r/4)} B U (Δ φ - φ)| ≤ C₄ * r² * ζ * M_Δ` where `‖Δ φ‖ ≤ M_Δ`. -/
lemma mp3_cauchy_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) :
    ∃ c₁ C₄ : ℝ, 0 < c₁ ∧ 0 < C₄ ∧
      ∀ {K h r Q E_bd B_min B_max : ℝ} {U : Field} {z₀ : ℂ} {φ : ℂ → ℝ} {M_Δ : ℝ},
        0 < K → 0 < h → 0 < r → r ≤ 1 → 4 ≤ Q → K * r = Q → 1 ≤ E_bd →
        hMin Ω K h U → Metric.closedBall z₀ r ⊆ Ω →
        0 ≤ B_min → B_min ≤ B_max →
        (∀ z ∈ Metric.closedBall z₀ r, B_min ≤ B U z ∧ B U z ≤ B_max ∧ B U z ≤ 2 / r ^ 2) →
        (∫ z in Metric.ball z₀ (r / 2), (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) ≤ E_bd) →
        Real.exp (B_max - B_min) * E_bd / Q ≤ c₁ →
        ContDiff ℝ smTop φ → tsupport φ ⊆ Metric.closedBall z₀ (r / 4) →
        0 ≤ M_Δ → (∀ z, |dx (dx φ) z + dy (dy φ) z| ≤ M_Δ) →
        |∫ z in Metric.ball z₀ (r / 4), B U z * (dx (dx φ) z + dy (dy φ) z - φ z)| ≤
          C₄ * r ^ 2 * (Real.exp (B_max - B_min) * E_bd / Q) * M_Δ := by
  -- Universal constants from `ampCut` derivative bound.
  obtain ⟨C_a, hCa_pos, hCa⟩ : ∃ C_a : ℝ, 0 < C_a ∧ ∀ t, |deriv ampCut t| ≤ C_a := by
    obtain ⟨C_r, hCr_pos, hCr⟩ := exists_ramp_deriv_bound
    exact ⟨C_r / (1 / 4 - 1 / 9), by positivity, fun t => by
      have hd : HasDerivAt ampCut (deriv ramp ((t - 1 / 9) / (1 / 4 - 1 / 9)) * (1 / (1 / 4 - 1 / 9))) t :=
        ((contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt).comp t
          (((hasDerivAt_id t).sub_const _).div_const _)
      rw [hd.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 4 - 1 / 9)), mul_one_div]
      exact div_le_div_of_nonneg_right (hCr _) (by norm_num)⟩
  let K_F : ℝ := Real.exp 2 * (12 * C_a + 16)
  let K_W : ℝ := 16 * K_F
  let K_A : ℝ := (1 / (Real.pi * (1 / 32) ^ 2)) * (Real.exp 2 * (Real.pi * (3 / 8) ^ 2) + K_W)
  let K_p : ℝ := K_W * K_A + Real.exp 2 * K_W + 4
  let K_pp : ℝ := (1 / (Real.pi * (1 / 32) ^ 2)) * K_p
  let c₁ : ℝ := 1 / (2 * K_pp)
  let K_v : ℝ := 2 * Real.exp 2 * K_W + 2 * K_pp
  refine ⟨c₁, K_v, by positivity, by positivity, ?_⟩
  intro K h r Q E_bd B_min B_max U z₀ φ M_Δ hK hh hr hr1 hQ hKr hE1 hm hsub hB0 hBmm hBbd hEn hζ hφ hφs hMΔ0 hMΔ
  let M_D := B_max - B_min
  let m := Real.exp (M_D / 2)
  let ζ := Real.exp M_D * E_bd / Q
  have hm_pos : 0 < m := Real.exp_pos _
  have hm_ge1 : 1 ≤ m := Real.one_le_exp (by dsimp [M_D]; linarith only [hBmm])
  have hm_sq : m ^ 2 = Real.exp M_D := by dsimp [m]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hMD_nn : 0 ≤ M_D := by dsimp [M_D]; linarith only [hBmm]
  have hP1 : ∀ z ∈ closure Ω, ‖U.1 z‖ ≤ 1 := hP_norm_le_one hΩ hK hm
  -- Rescaled fields on `ℂ`: `Bs(w) = B U (z₀ + r w)`, `Ps(w) = U.1 (z₀ + r w)`, `Ã = r A(z₀ + r ·)`.
  let Ps : ℂ → ℂ := fun w => U.1 (z₀ + (r : ℂ) * w)
  let A₁ : ℂ → ℝ := fun w => r * U.2.1 (z₀ + (r : ℂ) * w)
  let A₂ : ℂ → ℝ := fun w => r * U.2.2 (z₀ + (r : ℂ) * w)
  let Bs : ℂ → ℝ := fun w => B U (z₀ + (r : ℂ) * w)
  let phis : ℂ → ℝ := fun w => φ (z₀ + (r : ℂ) * w)
  have hsc_cd : ContDiff ℝ smTop (fun w : ℂ => z₀ + (r : ℂ) * w) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hPs_cd : ContDiff ℝ smTop Ps := hm.1.1.comp hsc_cd
  have hA₁_cd : ContDiff ℝ smTop A₁ := contDiff_const.mul (hm.1.2.1.comp hsc_cd)
  have hA₂_cd : ContDiff ℝ smTop A₂ := contDiff_const.mul (hm.1.2.2.comp hsc_cd)
  have hBs_cd : ContDiff ℝ smTop Bs := (contDiff_B hm.1).comp hsc_cd
  have hphis_cd : ContDiff ℝ smTop phis := hφ.comp hsc_cd
  have hmem_Ω : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, z₀ + (r : ℂ) * w ∈ Ω := fun w hw =>
    hsub (by
      simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le]
      have : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
      nlinarith only [this, hr])
  have hBs_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, B_min ≤ Bs w ∧ Bs w ≤ B_max ∧ Bs w ≤ 2 / r ^ 2 := fun w hw =>
    hBbd _ (by
      simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le]
      have : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
      nlinarith only [this, hr])
  -- Chain rule helpers for `z₀ + r * w`.
  have hdx_sc : ∀ (f : ℂ → ℝ) (w : ℂ), ContDiff ℝ smTop f →
      dx (fun q => f (z₀ + (r : ℂ) * q)) w = r * dx f (z₀ + (r : ℂ) * w) := fun f w hf => by
    have hl : HasDerivAt (fun t : ℝ => z₀ + (r : ℂ) * (w + (t : ℂ))) (r • (1 : ℂ)) 0 := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w).const_mul (r : ℂ)).const_add z₀
      exact this.congr_deriv (by simp [Complex.real_smul])
    have hfat : HasFDerivAt f (fderiv ℝ f (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, add_zero] using (hf.differentiable smTop_ne_zero (z₀ + (r : ℂ) * w)).hasFDerivAt
    have hc := hfat.comp_hasDerivAt (0 : ℝ) hl
    have hd : dx (fun q => f (z₀ + (r : ℂ) * q)) w = fderiv ℝ f (z₀ + (r : ℂ) * w) (r • (1 : ℂ)) := hc.deriv
    rw [hd, map_smul, ← dx_eq_fderiv (hf.differentiable smTop_ne_zero _), smul_eq_mul]
  have hdy_sc : ∀ (f : ℂ → ℝ) (w : ℂ), ContDiff ℝ smTop f →
      dy (fun q => f (z₀ + (r : ℂ) * q)) w = r * dy f (z₀ + (r : ℂ) * w) := fun f w hf => by
    have hl : HasDerivAt (fun t : ℝ => z₀ + (r : ℂ) * (w + Complex.I * (t : ℂ))) (r • Complex.I) 0 := by
      have := ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w).const_mul (r : ℂ)).const_add z₀
      exact this.congr_deriv (by simp [Complex.real_smul])
    have hfat : HasFDerivAt f (fderiv ℝ f (z₀ + (r : ℂ) * w)) (z₀ + (r : ℂ) * (w + Complex.I * ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hf.differentiable smTop_ne_zero (z₀ + (r : ℂ) * w)).hasFDerivAt
    have hc := hfat.comp_hasDerivAt (0 : ℝ) hl
    have hd : dy (fun q => f (z₀ + (r : ℂ) * q)) w = fderiv ℝ f (z₀ + (r : ℂ) * w) (r • Complex.I) := hc.deriv
    rw [hd, map_smul, ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _), smul_eq_mul]
  -- Biot-Savart potential `ω = radCut (7/16) (1/2) * (r² Bs)` giving `A_g = bsA ω` with `curl A_g = r² Bs` on `ball 0 (7/16)`.
  let ω : ℂ → ℝ := fun w => radCut (7 / 16) (1 / 2) w * (r ^ 2 * Bs w)
  have hω_cd : ContDiff ℝ smTop ω := (contDiff_radCut (7 / 16) (1 / 2)).mul (contDiff_const.mul hBs_cd)
  have hω_cs : HasCompactSupport ω := (hasCompactSupport_radCut (by norm_num) (by norm_num)).mul_right
  have hω_supp : ∀ w, w ∉ Metric.closedBall (0 : ℂ) (1 / 2) → ω w = 0 := fun w hw => by
    have hgt : 1 / 2 ≤ ‖w‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hw)).le
    dsimp [ω]; rw [radCut_zero_of_ge (by norm_num) (by norm_num) hgt, zero_mul]
  have hω_bd : ∀ w, |ω w| ≤ 2 := fun w => by
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) (1 / 2)
    · have hw1 : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.closedBall_subset_closedBall (by norm_num) hw
      have ⟨hb1, _, hb2⟩ := hBs_bd w hw1
      have hrm := radCut_mem_Icc (7 / 16) (1 / 2) w
      have hBnn : 0 ≤ Bs w := hB0.trans hb1
      have hrB : r ^ 2 * Bs w ≤ 2 := by
        have := mul_le_mul_of_nonneg_left hb2 (sq_nonneg r); field_simp [hr.ne'] at this; linarith only [this]
      rw [show ω w = radCut (7 / 16) (1 / 2) w * (r ^ 2 * Bs w) from rfl, abs_of_nonneg (mul_nonneg hrm.1 (mul_nonneg (sq_nonneg r) hBnn))]
      nlinarith only [hrm.1, hrm.2, hrB, mul_nonneg (sq_nonneg r) hBnn]
    · simp [hω_supp w hw]
  have hAg_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / 2), |bsA1 ω w| ≤ 2 ∧ |bsA2 ω w| ≤ 2 := fun w hw => by
    have h := bsA_norm_bound hω_cd.continuous (z₀ := 0) (R := 1 / 2) (M := 2) (by norm_num) (by norm_num) hω_supp hω_bd w hw
    exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩
  -- Construct `ps` with `dx ps = bsA2 ω`, `dy ps = -bsA1 ω`, `ps 0 = 0`, `|ps| ≤ 2` on `ball 0 (1/2)`.
  obtain ⟨ps₀, hps₀_cd, hps₀_d⟩ := poincare_ball (contDiff_bsA2 hω_cd hω_cs) (contDiff_bsA1 hω_cd hω_cs).neg
    (by norm_num : (0 : ℝ) < 1 / 2) fun w _ => by
      have hd0 := bsA_div_zero hω_cd hω_cs w
      have hn : dx (fun z => -bsA1 ω z) w = -dx (bsA1 ω) w := by dsimp [dx]; exact deriv.neg
      rw [hn]; linarith only [hd0]
  let ps : ℂ → ℝ := fun w => ps₀ w - ps₀ 0
  have hps_cd : ContDiff ℝ smTop ps := hps₀_cd.sub contDiff_const
  have hps_d : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), dx ps w = bsA2 ω w ∧ dy ps w = -bsA1 ω w := fun w hw => by
    have ⟨hx, hy⟩ := hps₀_d w hw
    exact ⟨by dsimp [ps, dx]; rw [deriv_sub_const]; exact hx, by dsimp [ps, dy]; rw [deriv_sub_const]; exact hy⟩
  have hps_bd : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), |ps w| ≤ 2 := fun w hw => by
    have hosc := ball_osc_from_grad (by norm_num : (0 : ℝ) < 1 / 2) hps_cd
      (fun q hq => (hps_d q hq).1) (fun q hq => (hps_d q hq).2)
      (fun q hq => (hAg_bd q (Metric.ball_subset_closedBall hq)).2)
      (fun q hq => by rw [abs_neg]; exact (hAg_bd q (Metric.ball_subset_closedBall hq)).1) hw
    have h0 : ps 0 = 0 := by dsimp [ps]; ring
    rw [h0, sub_zero] at hosc
    have hwn : ‖w‖ ≤ 1 / 2 := (by simpa [Metric.mem_ball] using hw : ‖w‖ < 1 / 2).le
    linarith only [hosc, hwn]
  -- Construct gauge shift `φ_g` on `ball 0 (7/16)` with `∇ φ_g = (A₁ - bsA1 ω, A₂ - bsA2 ω)`.
  have hcurl_A : ∀ w : ℂ, dx A₂ w - dy A₁ w = r ^ 2 * Bs w := fun w => by
    have hx := hdx_sc (fun q => r * U.2.2 q) w (contDiff_const.mul hm.1.2.2)
    have hy := hdy_sc (fun q => r * U.2.1 q) w (contDiff_const.mul hm.1.2.1)
    have hx1 : dx (fun q => r * U.2.2 q) (z₀ + (r : ℂ) * w) = r * dx U.2.2 (z₀ + (r : ℂ) * w) := by
      dsimp [dx]
      exact (((hasDerivAt_x_comp (hm.1.2.2.differentiable smTop_ne_zero _)).congr_deriv
        (dx_eq_fderiv (hm.1.2.2.differentiable smTop_ne_zero _)).symm).const_mul r).deriv
    have hy1 : dy (fun q => r * U.2.1 q) (z₀ + (r : ℂ) * w) = r * dy U.2.1 (z₀ + (r : ℂ) * w) := by
      dsimp [dy]
      exact (((hasDerivAt_y_comp (hm.1.2.1.differentiable smTop_ne_zero _)).congr_deriv
        (dy_eq_fderiv (hm.1.2.1.differentiable smTop_ne_zero _)).symm).const_mul r).deriv
    rw [show A₂ = fun q => r * U.2.2 (z₀ + (r : ℂ) * q) from rfl,
        show A₁ = fun q => r * U.2.1 (z₀ + (r : ℂ) * q) from rfl,
        hx, hy, hx1, hy1]
    dsimp [Bs, B]; ring
  obtain ⟨φ_g, hφg_cd, hφg_d⟩ := poincare_ball (hA₁_cd.sub (contDiff_bsA1 hω_cd hω_cs))
    (hA₂_cd.sub (contDiff_bsA2 hω_cd hω_cs)) (by norm_num : (0 : ℝ) < 7 / 16) fun w hw => by
      have h1 := dx_sub_ (hA₂_cd.differentiable smTop_ne_zero) ((contDiff_bsA2 hω_cd hω_cs).differentiable smTop_ne_zero) w
      have h2 := dy_sub_ (hA₁_cd.differentiable smTop_ne_zero) ((contDiff_bsA1 hω_cd hω_cs).differentiable smTop_ne_zero) w
      have hc := bsA_curl_eq hω_cd hω_cs w
      have hωw : ω w = r ^ 2 * Bs w := by
        dsimp [ω]; rw [radCut_one_of_le (by norm_num) (by norm_num) (by simpa [Metric.mem_ball] using hw : ‖w‖ < 7 / 16).le, one_mul]
      rw [h1, h2]; linarith only [hcurl_A w, hc, hωw]
  -- Define gauge-transformed `P_g = Ps * exp(-i φ_g)` and `us = ps - Bs + (B_min + B_max)/2`.
  let P_g : ℂ → ℂ := fun w => Ps w * Complex.exp (-Complex.I * (φ_g w : ℂ))
  have hPg_cd : ContDiff ℝ smTop P_g :=
    hPs_cd.mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφg_cd)))
  have hPg_n : ∀ w, ‖P_g w‖ = ‖Ps w‖ := fun w => by
    dsimp [P_g]; rw [norm_mul, show -Complex.I * (φ_g w : ℂ) = Complex.I * ((-φ_g w : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  let c₀ : ℝ := (B_min + B_max) / 2
  let us : ℂ → ℝ := fun w => ps w - Bs w + c₀
  have hus_cd : ContDiff ℝ smTop us := (hps_cd.sub hBs_cd).add contDiff_const
  have hus_bd : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), |us w| ≤ M_D / 2 + 2 := fun w hw => by
    have ⟨hb1, hb2, _⟩ := hBs_bd w (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hw))
    have hp := hps_bd w hw
    have hBc : |Bs w - c₀| ≤ M_D / 2 := abs_le.mpr ⟨by dsimp [c₀, M_D]; linarith only [hb1], by dsimp [c₀, M_D]; linarith only [hb2]⟩
    calc |us w| = |ps w - (Bs w - c₀)| := by congr 1; dsimp [us]; ring
      _ ≤ |ps w| + |Bs w - c₀| := abs_sub _ _
      _ ≤ 2 + M_D / 2 := add_le_add hp hBc
      _ = M_D / 2 + 2 := by ring
  -- Covariant derivatives of `P_g` with respect to `bsA ω`, and exact `∂̄ F_±` formula!
  have hcov_Pg : ∀ w ∈ Metric.ball (0 : ℂ) (7 / 16),
      deriv (fun t : ℝ => P_g (w + (t : ℂ))) 0 - Complex.I * (bsA1 ω w : ℂ) * P_g w =
        (r : ℂ) * covX U (z₀ + (r : ℂ) * w) * Complex.exp (-Complex.I * (φ_g w : ℂ)) ∧
      deriv (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) 0 - Complex.I * (bsA2 ω w : ℂ) * P_g w =
        (r : ℂ) * covY U (z₀ + (r : ℂ) * w) * Complex.exp (-Complex.I * (φ_g w : ℂ)) := fun w hw => by
    have ⟨hφx, hφy⟩ := hφg_d w hw
    have hPx : HasDerivAt (fun t : ℝ => Ps (w + (t : ℂ)))
        ((r : ℂ) * deriv (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + (s : ℂ))) 0) 0 := by
      have hU0 : HasDerivAt (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + (s : ℂ)))
          (deriv (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + (s : ℂ))) 0) 0 :=
        ((hm.1.1.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero (0 : ℝ)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => r * t) r 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
      have heq : (fun t : ℝ => Ps (w + (t : ℂ))) = fun t : ℝ => U.1 (z₀ + (r : ℂ) * w + ((r * t : ℝ) : ℂ)) :=
        funext fun t => by dsimp [Ps]; congr 1; push_cast; ring
      have hU0' : HasDerivAt (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + (s : ℂ)))
          (deriv (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + (s : ℂ))) 0) (r * 0) := by rwa [mul_zero]
      rw [heq]; exact (hU0'.scomp (0 : ℝ) hlin).congr_deriv (by simp [Complex.real_smul])
    have hPy : HasDerivAt (fun t : ℝ => Ps (w + Complex.I * (t : ℂ)))
        ((r : ℂ) * deriv (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + Complex.I * (s : ℂ))) 0) 0 := by
      have hU0 : HasDerivAt (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + Complex.I * (s : ℂ)))
          (deriv (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + Complex.I * (s : ℂ))) 0) 0 :=
        ((hm.1.1.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero (0 : ℝ)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => r * t) r 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
      have heq : (fun t : ℝ => Ps (w + Complex.I * (t : ℂ))) = fun t : ℝ => U.1 (z₀ + (r : ℂ) * w + Complex.I * ((r * t : ℝ) : ℂ)) :=
        funext fun t => by dsimp [Ps]; congr 1; push_cast; ring
      have hU0' : HasDerivAt (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + Complex.I * (s : ℂ)))
          (deriv (fun s : ℝ => U.1 (z₀ + (r : ℂ) * w + Complex.I * (s : ℂ))) 0) (r * 0) := by rwa [mul_zero]
      rw [heq]; exact (hU0'.scomp (0 : ℝ) hlin).congr_deriv (by simp [Complex.real_smul])
    have hexp_x : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ_g (w + (t : ℂ)) : ℂ)))
        (-Complex.I * (dx φ_g w : ℂ) * Complex.exp (-Complex.I * (φ_g w : ℂ))) 0 := by
      have hdφ : HasDerivAt (fun t : ℝ => (φ_g (w + (t : ℂ)) : ℂ)) (dx φ_g w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_x_comp (hφg_cd.differentiable smTop_ne_zero w)).congr_deriv
            (dx_eq_fderiv (hφg_cd.differentiable smTop_ne_zero w)).symm)
      exact ((hdφ.const_mul (-Complex.I)).cexp).congr_deriv (by simp only [Complex.ofReal_zero, add_zero]; ring)
    have hexp_y : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ_g (w + Complex.I * (t : ℂ)) : ℂ)))
        (-Complex.I * (dy φ_g w : ℂ) * Complex.exp (-Complex.I * (φ_g w : ℂ))) 0 := by
      have hdφ : HasDerivAt (fun t : ℝ => (φ_g (w + Complex.I * (t : ℂ)) : ℂ)) (dy φ_g w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_y_comp (hφg_cd.differentiable smTop_ne_zero w)).congr_deriv
            (dy_eq_fderiv (hφg_cd.differentiable smTop_ne_zero w)).symm)
      exact ((hdφ.const_mul (-Complex.I)).cexp).congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring)
    constructor
    · rw [show (fun t : ℝ => P_g (w + (t : ℂ))) = (fun t : ℝ => Ps (w + (t : ℂ))) * (fun t : ℝ => Complex.exp (-Complex.I * (φ_g (w + (t : ℂ)) : ℂ))) from rfl,
          (hPx.mul hexp_x).deriv]
      simp only [Complex.ofReal_zero, add_zero]
      rw [hφx]; dsimp only [P_g, covX, A₁, Ps]; push_cast; ring
    · rw [show (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) = (fun t : ℝ => Ps (w + Complex.I * (t : ℂ))) * (fun t : ℝ => Complex.exp (-Complex.I * (φ_g (w + Complex.I * (t : ℂ)) : ℂ))) from rfl,
          (hPy.mul hexp_y).deriv]
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      rw [hφy]; dsimp only [P_g, covY, A₂, Ps]; push_cast; ring
  let Fp : ℂ → ℂ := mp3Fp P_g us
  let Fm : ℂ → ℂ := mp3Fm P_g us
  have hFp_cd : ContDiff ℝ smTop Fp := contDiff_mp3Fp hPg_cd hus_cd
  have hFm_cd : ContDiff ℝ smTop Fm := contDiff_mp3Fm hPg_cd hus_cd
  have hFp_ub : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖Fp w‖ ≤ Real.exp (us w) := fun w _ => norm_mp3Fp_le_exp P_g us w
  have hFm_ub : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖Fm w‖ ≤ Real.exp (-us w) := fun w _ => norm_mp3Fm_le_exp P_g us w
  have hFp_bd : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖Fp w‖ ≤ Real.exp 2 * m := fun w hw =>
    (hFp_ub w hw).trans (by rw [show Real.exp 2 * m = Real.exp (M_D / 2 + 2) by dsimp [m]; rw [← Real.exp_add]; ring_nf]; exact Real.exp_le_exp.mpr (abs_le.mp (hus_bd w hw)).2)
  have hFm_bd : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ‖Fm w‖ ≤ Real.exp 2 * m := fun w hw =>
    (hFm_ub w hw).trans (by rw [show Real.exp 2 * m = Real.exp (M_D / 2 + 2) by dsimp [m]; rw [← Real.exp_add]; ring_nf]; exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hus_bd w hw)).1]))
  have hFpFm_eq : ∀ w, Fp w * Fm w = ((ampCut (‖P_g w‖ ^ 2) ^ 2 : ℝ) : ℂ) := mp3Fp_mul_mp3Fm P_g us
  have hdbar_bd : ∀ w ∈ Metric.ball (0 : ℂ) (7 / 16),
      let rX := ‖covX U (z₀ + (r : ℂ) * w)‖ * r
      let rY := ‖covY U (z₀ + (r : ℂ) * w)‖ * r
      ‖deriv (fun t : ℝ => Fp (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => Fp (w + Complex.I * (t : ℂ))) 0‖ ≤
        Real.exp 2 * m * (if ‖P_g w‖ ^ 2 ≤ 1 / 4 then (12 * C_a + 16) * (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2)
          else 4 * (1 - ‖P_g w‖ ^ 2) * (rX + rY)) ∧
      ‖deriv (fun t : ℝ => Fm (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => Fm (w + Complex.I * (t : ℂ))) 0‖ ≤
        Real.exp 2 * m * (if ‖P_g w‖ ^ 2 ≤ 1 / 4 then (12 * C_a + 16) * (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2)
          else 4 * (1 - ‖P_g w‖ ^ 2) * (rX + rY)) := by
    intro w hw rX rY
    have h12 : w ∈ Metric.ball (0 : ℂ) (1 / 2) := Metric.ball_subset_ball (by norm_num) hw
    have h1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) h12
    have hP_le1 : ‖P_g w‖ ≤ 1 := by rw [hPg_n]; exact hP1 _ (subset_closure (hmem_Ω w (Metric.ball_subset_closedBall h1)))
    have ⟨hcovx, hcovy⟩ := hcov_Pg w hw
    have hexp_n : ‖Complex.exp (-Complex.I * (φ_g w : ℂ))‖ = 1 := by
      rw [show -Complex.I * (φ_g w : ℂ) = Complex.I * ((-φ_g w : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal]
    have hXn : ‖deriv (fun t : ℝ => P_g (w + (t : ℂ))) 0 - Complex.I * (bsA1 ω w : ℂ) * P_g w‖ = rX := by
      rw [hcovx, norm_mul, norm_mul, hexp_n, mul_one, Complex.norm_of_nonneg hr.le]; dsimp [rX]; ring
    have hYn : ‖deriv (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) 0 - Complex.I * (bsA2 ω w : ℂ) * P_g w‖ = rY := by
      rw [hcovy, norm_mul, norm_mul, hexp_n, mul_one, Complex.norm_of_nonneg hr.le]; dsimp [rY]; ring
    have hconj_e : starRingEnd ℂ (Complex.exp (-Complex.I * (φ_g w : ℂ))) * Complex.exp (-Complex.I * (φ_g w : ℂ)) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hexp_n]; simp
    have hBx : dx Bs w = -(starRingEnd ℂ (P_g w) * (deriv (fun t : ℝ => P_g (w + Complex.I * (t : ℂ))) 0 - Complex.I * (bsA2 ω w : ℂ) * P_g w)).im := by
      have hx := hdx_sc (B U) w (contDiff_B hm.1)
      have hxb := hdx_B hΩ hK hm (z₀ + (r : ℂ) * w) (subset_closure (hmem_Ω w (Metric.ball_subset_closedBall h1)))
      have heq_p : starRingEnd ℂ (P_g w) * ((r : ℂ) * covY U (z₀ + (r : ℂ) * w) * Complex.exp (-Complex.I * (φ_g w : ℂ))) =
          (r : ℂ) * (starRingEnd ℂ (U.1 (z₀ + (r : ℂ) * w)) * covY U (z₀ + (r : ℂ) * w)) := by
        calc starRingEnd ℂ (U.1 (z₀ + (r : ℂ) * w) * Complex.exp (-Complex.I * (φ_g w : ℂ))) * ((r : ℂ) * covY U (z₀ + (r : ℂ) * w) * Complex.exp (-Complex.I * (φ_g w : ℂ)))
            = (r : ℂ) * (starRingEnd ℂ (U.1 (z₀ + (r : ℂ) * w)) * covY U (z₀ + (r : ℂ) * w)) * (starRingEnd ℂ (Complex.exp (-Complex.I * (φ_g w : ℂ))) * Complex.exp (-Complex.I * (φ_g w : ℂ))) := by rw [map_mul]; ring
          _ = _ := by rw [hconj_e, mul_one]
      change dx (fun q => B U (z₀ + (r : ℂ) * q)) w = _
      rw [hx, hxb, hcovy, heq_p, Complex.im_ofReal_mul]; ring
    have hBy : dy Bs w = (starRingEnd ℂ (P_g w) * (deriv (fun t : ℝ => P_g (w + (t : ℂ))) 0 - Complex.I * (bsA1 ω w : ℂ) * P_g w)).im := by
      have hy := hdy_sc (B U) w (contDiff_B hm.1)
      have hyb := hdy_B hΩ hK hm (z₀ + (r : ℂ) * w) (subset_closure (hmem_Ω w (Metric.ball_subset_closedBall h1)))
      have heq_p : starRingEnd ℂ (P_g w) * ((r : ℂ) * covX U (z₀ + (r : ℂ) * w) * Complex.exp (-Complex.I * (φ_g w : ℂ))) =
          (r : ℂ) * (starRingEnd ℂ (U.1 (z₀ + (r : ℂ) * w)) * covX U (z₀ + (r : ℂ) * w)) := by
        calc starRingEnd ℂ (U.1 (z₀ + (r : ℂ) * w) * Complex.exp (-Complex.I * (φ_g w : ℂ))) * ((r : ℂ) * covX U (z₀ + (r : ℂ) * w) * Complex.exp (-Complex.I * (φ_g w : ℂ)))
            = (r : ℂ) * (starRingEnd ℂ (U.1 (z₀ + (r : ℂ) * w)) * covX U (z₀ + (r : ℂ) * w)) * (starRingEnd ℂ (Complex.exp (-Complex.I * (φ_g w : ℂ))) * Complex.exp (-Complex.I * (φ_g w : ℂ))) := by rw [map_mul]; ring
          _ = _ := by rw [hconj_e, mul_one]
      change dy (fun q => B U (z₀ + (r : ℂ) * q)) w = _
      rw [hy, hyb, hcovx, heq_p, Complex.im_ofReal_mul]
    have hux : dx us w = bsA2 ω w - dx Bs w := by
      have h1 := dx_sub_ (hps_cd.differentiable smTop_ne_zero) (hBs_cd.differentiable smTop_ne_zero) w
      have h2 : dx us w = dx (fun q => ps q - Bs q) w := by dsimp [us, dx]; rw [deriv_add_const]
      rw [h2, h1, (hps_d w h12).1]
    have huy : dy us w = -bsA1 ω w - dy Bs w := by
      have h1 := dy_sub_ (hps_cd.differentiable smTop_ne_zero) (hBs_cd.differentiable smTop_ne_zero) w
      have h2 : dy us w = dy (fun q => ps q - Bs q) w := by dsimp [us, dy]; rw [deriv_add_const]
      rw [h2, h1, (hps_d w h12).2]
    exact mp3_dbar_pt hCa_pos hCa hm_pos rfl (by positivity) (by positivity) hPg_cd hus_cd hP_le1 (hus_bd w h12) hXn hYn hBx hBy hux huy
  -- Define `g_± = χ * (∂_x F_± + i ∂_y F_±)` with `χ = radCut (3/8) (7/16)`, `W_± = cauchyBS g_±`, `A_± = F_± - W_±`.
  let χ : ℂ → ℝ := radCut (3 / 8) (7 / 16)
  have hχ_cd : ContDiff ℝ smTop χ := contDiff_radCut (3 / 8) (7 / 16)
  have hχ_cs : HasCompactSupport χ := hasCompactSupport_radCut (by norm_num) (by norm_num)
  have hdbar_cd : ∀ (F : ℂ → ℂ), ContDiff ℝ smTop F →
      ContDiff ℝ smTop (fun w => deriv (fun t : ℝ => F (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => F (w + Complex.I * (t : ℂ))) 0) :=
    mp3_hdbar_cd
  let gp : ℂ → ℂ := fun w => (χ w : ℂ) * (deriv (fun t : ℝ => Fp (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => Fp (w + Complex.I * (t : ℂ))) 0)
  let gm : ℂ → ℂ := fun w => (χ w : ℂ) * (deriv (fun t : ℝ => Fm (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => Fm (w + Complex.I * (t : ℂ))) 0)
  have hgp_cd : ContDiff ℝ smTop gp := (Complex.ofRealCLM.contDiff.comp hχ_cd).mul (hdbar_cd Fp hFp_cd)
  have hgm_cd : ContDiff ℝ smTop gm := (Complex.ofRealCLM.contDiff.comp hχ_cd).mul (hdbar_cd Fm hFm_cd)
  have hgp_cs : HasCompactSupport gp := (hχ_cs.comp_left Complex.ofReal_zero).mul_right
  have hgm_cs : HasCompactSupport gm := (hχ_cs.comp_left Complex.ofReal_zero).mul_right
  have hgp_supp : tsupport gp ⊆ Metric.closedBall (0 : ℂ) (1 / 2) :=
    closure_minimal (fun w hw => Metric.closedBall_subset_closedBall (by norm_num) (tsupport_radCut_subset (by norm_num) (by norm_num)
      (subset_tsupport χ fun h0 => hw (by dsimp [gp]; simp [h0])))) Metric.isClosed_closedBall
  have hgm_supp : tsupport gm ⊆ Metric.closedBall (0 : ℂ) (1 / 2) :=
    closure_minimal (fun w hw => Metric.closedBall_subset_closedBall (by norm_num) (tsupport_radCut_subset (by norm_num) (by norm_num)
      (subset_tsupport χ fun h0 => hw (by dsimp [gm]; simp [h0])))) Metric.isClosed_closedBall
  -- Rescaled energy bound on `ball 0 (1/2)`.
  let edens : ℂ → ℝ := fun w => (‖covX U (z₀ + (r : ℂ) * w)‖ * r) ^ 2 + (‖covY U (z₀ + (r : ℂ) * w)‖ * r) ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2
  have hedens_cd : Continuous edens := by
    obtain ⟨hcx', hcy'⟩ := mp3_cont_cov hm.1
    exact (((hcx'.comp hsc_cd.continuous).norm.mul continuous_const).pow 2).add
      (((hcy'.comp hsc_cd.continuous).norm.mul continuous_const).pow 2) |>.add
      (continuous_const.mul ((continuous_const.sub (hPg_cd.continuous.norm.pow 2)).pow 2))
  have hedens_int : ∫ w in Metric.ball (0 : ℂ) (1 / 2), edens w ≤ E_bd := by
    have heq_e : ∀ w, edens w = r ^ 2 * (‖covX U (z₀ + (r : ℂ) * w)‖ ^ 2 + ‖covY U (z₀ + (r : ℂ) * w)‖ ^ 2 +
        K ^ 2 * (1 - ‖U.1 (z₀ + (r : ℂ) * w)‖ ^ 2) ^ 2) := fun w => by
      dsimp [edens]; rw [hPg_n]; dsimp [Ps]; rw [← hKr]; ring
    simp_rw [heq_e]
    have hcov := mp3_cov_int_ball hr z₀ (fun z => ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2) (1 / 2)
    rw [hcov, show r * (1 / 2) = r / 2 by ring]
    exact hEn
  have hg_L1 : ∀ (g : ℂ → ℂ), (g = gp ∨ g = gm) →
      ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), ‖g y‖ ≤ 4 * K_F * m * E_bd / Q := fun g hg => by
    have hgc : Continuous g := by rcases hg with rfl | rfl; exact hgp_cd.continuous; exact hgm_cd.continuous
    have h1 : ∫ y in Metric.ball (0 : ℂ) (1 / 2), ‖g y‖ = ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), ‖g y‖ :=
      MeasureTheory.setIntegral_congr_set (ball_ae_eq_cb (1 / 2))
    rw [← h1]
    refine (setIntegral_mono_on (hgc.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2)) |>.mono_set Metric.ball_subset_closedBall)
      (((hedens_cd.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set Metric.ball_subset_closedBall).const_mul (4 * K_F * m / Q))
      measurableSet_ball fun w hw => ?_).trans (by
        rw [integral_const_mul]
        calc (4 * K_F * m / Q) * ∫ w in Metric.ball (0 : ℂ) (1 / 2), edens w
            ≤ (4 * K_F * m / Q) * E_bd := mul_le_mul_of_nonneg_left hedens_int (by positivity)
          _ = 4 * K_F * m * E_bd / Q := by ring)
    by_cases h716 : w ∈ Metric.ball (0 : ℂ) (7 / 16)
    · have hdb := hdbar_bd w h716
      have hχm := radCut_mem_Icc (3 / 8) (7 / 16) w
      have hgw_le : ‖g w‖ ≤ Real.exp 2 * m *
          (if ‖P_g w‖ ^ 2 ≤ 1 / 4 then (12 * C_a + 16) * (‖covX U (z₀ + (r : ℂ) * w)‖ * r + ‖covY U (z₀ + (r : ℂ) * w)‖ * r + 2) * (1 - ‖P_g w‖ ^ 2)
           else 4 * (1 - ‖P_g w‖ ^ 2) * (‖covX U (z₀ + (r : ℂ) * w)‖ * r + ‖covY U (z₀ + (r : ℂ) * w)‖ * r)) := by
        rcases hg with rfl | rfl
        · dsimp [gp]; rw [norm_mul, Complex.norm_of_nonneg hχm.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hχm.2).trans hdb.1
        · dsimp [gm]; rw [norm_mul, Complex.norm_of_nonneg hχm.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hχm.2).trans hdb.2
      have hP1w : ‖P_g w‖ ≤ 1 := by rw [hPg_n]; exact hP1 _ (subset_closure (hmem_Ω w (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hw))))
      have h1f : 0 ≤ 1 - ‖P_g w‖ ^ 2 := by nlinarith only [hP1w, norm_nonneg (P_g w)]
      set rX := ‖covX U (z₀ + (r : ℂ) * w)‖ * r
      set rY := ‖covY U (z₀ + (r : ℂ) * w)‖ * r
      have hQ1 : 1 ≤ Q := by linarith only [hQ]
      have hcs : (rX + rY) * (1 - ‖P_g w‖ ^ 2) ≤ (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) / Q := by
        rw [le_div_iff₀ hQ_pos]
        nlinarith only [sq_nonneg (rX - Q * (1 - ‖P_g w‖ ^ 2) / 2), sq_nonneg (rY - Q * (1 - ‖P_g w‖ ^ 2) / 2),
          hQ1, sq_nonneg (Q * (1 - ‖P_g w‖ ^ 2))]
      refine hgw_le.trans ?_
      dsimp only [K_F, edens]
      split_ifs with h4
      · have h12' : 3 / 4 ≤ 1 - ‖P_g w‖ ^ 2 := by linarith only [h4]
        have hlin : 2 * (1 - ‖P_g w‖ ^ 2) ≤ 3 * (Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) / Q := by
          rw [le_div_iff₀ hQ_pos]
          have hq : 2 ≤ 3 * Q * (1 - ‖P_g w‖ ^ 2) := by nlinarith only [h12', hQ]
          nlinarith only [hq, h1f, show Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2 = Q * (1 - ‖P_g w‖ ^ 2) * (Q * (1 - ‖P_g w‖ ^ 2)) by ring]
        have hlin' : 2 * (1 - ‖P_g w‖ ^ 2) ≤ 3 * (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) / Q := by
          refine hlin.trans (div_le_div_of_nonneg_right ?_ hQ_pos.le)
          linarith only [sq_nonneg rX, sq_nonneg rY]
        have hcomb : (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2) ≤ 4 * (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) / Q := by
          rw [add_mul]
          rw [mul_div_assoc] at hlin' ⊢
          linarith only [hcs, hlin']
        calc Real.exp 2 * m * ((12 * C_a + 16) * (rX + rY + 2) * (1 - ‖P_g w‖ ^ 2))
            = Real.exp 2 * (12 * C_a + 16) * m * ((rX + rY + 2) * (1 - ‖P_g w‖ ^ 2)) := by ring
          _ ≤ Real.exp 2 * (12 * C_a + 16) * m * (4 * (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) / Q) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = 4 * (Real.exp 2 * (12 * C_a + 16)) * m / Q * (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) := by ring
      · have hmul : 4 * (1 - ‖P_g w‖ ^ 2) * (rX + rY) ≤ 4 * (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) / Q := by
          calc 4 * (1 - ‖P_g w‖ ^ 2) * (rX + rY) = 4 * ((rX + rY) * (1 - ‖P_g w‖ ^ 2)) := by ring
            _ ≤ 4 * ((rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) / Q) := mul_le_mul_of_nonneg_left hcs (by norm_num)
            _ = _ := by ring
        calc Real.exp 2 * m * (4 * (1 - ‖P_g w‖ ^ 2) * (rX + rY))
            ≤ Real.exp 2 * m * (4 * (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) / Q) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = 4 * (Real.exp 2 * 1) * m / Q * (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) := by ring
          _ ≤ 4 * (Real.exp 2 * (12 * C_a + 16)) * m / Q * (rX ^ 2 + rY ^ 2 + Q ^ 2 * (1 - ‖P_g w‖ ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (by linarith only [hCa_pos]) (Real.exp_pos 2).le)
                      (by norm_num))
                    hm_pos.le)
                  hQ_pos.le)
                (by positivity)
    · have hχ0 : χ w = 0 := radCut_zero_of_ge (by norm_num) (by norm_num) (by
        have := not_lt.mp (by simpa [Metric.mem_ball] using h716); exact this)
      have hg0 : g w = 0 := by rcases hg with rfl | rfl <;> simp [gp, gm, hχ0]
      rw [hg0, norm_zero]; positivity
  let Wp := cauchyBS gp
  let Wm := cauchyBS gm
  let Ap : ℂ → ℂ := fun w => Fp w - Wp w
  let Am : ℂ → ℂ := fun w => Fm w - Wm w
  have hWp_cd : ContDiff ℝ smTop Wp := contDiff_cauchyBS hgp_cd hgp_cs
  have hWm_cd : ContDiff ℝ smTop Wm := contDiff_cauchyBS hgm_cd hgm_cs
  have hAp_cd : ContDiff ℝ smTop Ap := hFp_cd.sub hWp_cd
  have hAm_cd : ContDiff ℝ smTop Am := hFm_cd.sub hWm_cd
  have hWp_L1 : ∫ w in Metric.ball (0 : ℂ) (1 / 2), ‖Wp w‖ ≤ K_W * m * E_bd / Q := by
    calc ∫ w in Metric.ball (0 : ℂ) (1 / 2), ‖Wp w‖
        ≤ 4 * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), ‖gp y‖ := cauchyBS_L1_bound hgp_cd hgp_cs hgp_supp
      _ ≤ 4 * (4 * K_F * m * E_bd / Q) := mul_le_mul_of_nonneg_left (hg_L1 gp (Or.inl rfl)) (by norm_num)
      _ = K_W * m * E_bd / Q := by dsimp [K_W]; ring
  have hWm_L1 : ∫ w in Metric.ball (0 : ℂ) (1 / 2), ‖Wm w‖ ≤ K_W * m * E_bd / Q := by
    calc ∫ w in Metric.ball (0 : ℂ) (1 / 2), ‖Wm w‖
        ≤ 4 * ∫ y in Metric.closedBall (0 : ℂ) (1 / 2), ‖gm y‖ := cauchyBS_L1_bound hgm_cd hgm_cs hgm_supp
      _ ≤ 4 * (4 * K_F * m * E_bd / Q) := mul_le_mul_of_nonneg_left (hg_L1 gm (Or.inr rfl)) (by norm_num)
      _ = K_W * m * E_bd / Q := by dsimp [K_W]; ring
  -- `Ap` and `Am` are holomorphic on `ball 0 (3/8)`.
  have hcr_sub : ∀ (F g : ℂ → ℂ), ContDiff ℝ smTop F → ContDiff ℝ smTop g → HasCompactSupport g →
      ∀ w ∈ Metric.ball (0 : ℂ) (3 / 8),
        g w = deriv (fun t : ℝ => F (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => F (w + Complex.I * (t : ℂ))) 0 →
        deriv (fun t : ℝ => (F - cauchyBS g) (w + (t : ℂ))) 0 +
          Complex.I * deriv (fun t : ℝ => (F - cauchyBS g) (w + Complex.I * (t : ℂ))) 0 = 0 := by
    intro F g hF hg hcs w hw hgw
    have hdFx : DifferentiableAt ℝ (fun t : ℝ => F (w + (t : ℂ))) 0 :=
      (hF.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
    have hdFy : DifferentiableAt ℝ (fun t : ℝ => F (w + Complex.I * (t : ℂ))) 0 :=
      (hF.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0
    have hdWx : DifferentiableAt ℝ (fun t : ℝ => cauchyBS g (w + (t : ℂ))) 0 :=
      ((contDiff_cauchyBS hg hcs).comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
    have hdWy : DifferentiableAt ℝ (fun t : ℝ => cauchyBS g (w + Complex.I * (t : ℂ))) 0 :=
      ((contDiff_cauchyBS hg hcs).comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0
    have hsubx : deriv (fun t : ℝ => (F - cauchyBS g) (w + (t : ℂ))) 0 =
        deriv (fun t : ℝ => F (w + (t : ℂ))) 0 - deriv (fun t : ℝ => cauchyBS g (w + (t : ℂ))) 0 :=
      deriv_sub hdFx hdWx
    have hsuby : deriv (fun t : ℝ => (F - cauchyBS g) (w + Complex.I * (t : ℂ))) 0 =
        deriv (fun t : ℝ => F (w + Complex.I * (t : ℂ))) 0 - deriv (fun t : ℝ => cauchyBS g (w + Complex.I * (t : ℂ))) 0 :=
      deriv_sub hdFy hdWy
    rw [hsubx, hsuby]
    have hdb := dbar_cauchyBS hg hcs w
    rw [hgw] at hdb
    linear_combination -hdb
  have hAp_cr : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 8),
      deriv (fun t : ℝ => Ap (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => Ap (w + Complex.I * (t : ℂ))) 0 = 0 :=
    fun w hw => hcr_sub Fp gp hFp_cd hgp_cd hgp_cs w hw (by
      dsimp [gp, χ]; rw [radCut_one_of_le (by norm_num) (by norm_num) (by simpa [Metric.mem_ball] using hw : ‖w‖ < 3 / 8).le]; simp)
  have hAm_cr : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 8),
      deriv (fun t : ℝ => Am (w + (t : ℂ))) 0 + Complex.I * deriv (fun t : ℝ => Am (w + Complex.I * (t : ℂ))) 0 = 0 :=
    fun w hw => hcr_sub Fm gm hFm_cd hgm_cd hgm_cs w hw (by
      dsimp [gm, χ]; rw [radCut_one_of_le (by norm_num) (by norm_num) (by simpa [Metric.mem_ball] using hw : ‖w‖ < 3 / 8).le]; simp)
  obtain ⟨hAp_ne, hv_harm, hvu_L1⟩ := mp3_holom_vu_L1 hQ hMD_nn rfl rfl hζ (by positivity) rfl rfl rfl rfl rfl
    (by linarith only [hE1]) hFp_cd hFm_cd hWp_cd hWm_cd hus_cd hedens_cd
    (fun _ => by dsimp [edens]; positivity) hFp_ub hFm_ub hus_bd hFpFm_eq
    (fun q => by dsimp [edens]; linarith only [sq_nonneg (‖covX U (z₀ + (r : ℂ) * q)‖ * r), sq_nonneg (‖covY U (z₀ + (r : ℂ) * q)‖ * r)])
    hedens_int hWp_L1 hWm_L1 hAp_cr hAm_cr
  let v : ℂ → ℝ := fun w => Real.log ‖Ap w‖
  -- Express `∫_{ball z₀ (r/4)} B U (Δ φ - φ) = ∫_{ball 0 (1/4)} (v - us) Δ phis` via IBP & change of variables!
  have hphis_supp : tsupport phis ⊆ Metric.closedBall (0 : ℂ) (1 / 4) := by
    refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
    have hmem : z₀ + (r : ℂ) * w ∈ Metric.closedBall z₀ (r / 4) := hφs (subset_tsupport φ hw)
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le, sub_zero] at hmem ⊢
    nlinarith only [hmem, hr]
  have hΔ_sc : ∀ w, dx (dx phis) w + dy (dy phis) w = r ^ 2 * (dx (dx φ) (z₀ + (r : ℂ) * w) + dy (dy φ) (z₀ + (r : ℂ) * w)) := fun w => by
    have hxx : dx (dx phis) w = r ^ 2 * dx (dx φ) (z₀ + (r : ℂ) * w) := by
      have h1 : dx phis = fun q => r * dx φ (z₀ + (r : ℂ) * q) := funext fun q => hdx_sc φ q hφ
      rw [h1]
      have h2 : dx (fun q => r * dx φ (z₀ + (r : ℂ) * q)) w = r * dx (fun q => dx φ (z₀ + (r : ℂ) * q)) w := by
        dsimp [dx]; exact deriv_const_mul r (((contDiff_dx hφ).comp hsc_cd).differentiable smTop_ne_zero w |> hasDerivAt_x_comp |>.differentiableAt)
      rw [h2, hdx_sc (dx φ) w (contDiff_dx hφ)]; ring
    have hyy : dy (dy phis) w = r ^ 2 * dy (dy φ) (z₀ + (r : ℂ) * w) := by
      have h1 : dy phis = fun q => r * dy φ (z₀ + (r : ℂ) * q) := funext fun q => hdy_sc φ q hφ
      rw [h1]
      have h2 : dy (fun q => r * dy φ (z₀ + (r : ℂ) * q)) w = r * dy (fun q => dy φ (z₀ + (r : ℂ) * q)) w := by
        dsimp [dy]; exact deriv_const_mul r (((contDiff_dy hφ).comp hsc_cd).differentiable smTop_ne_zero w |> hasDerivAt_y_comp |>.differentiableAt)
      rw [h2, hdy_sc (dy φ) w (contDiff_dy hφ)]; ring
    rw [hxx, hyy]; ring
  have hchg : ∫ z in Metric.ball z₀ (r / 4), B U z * (dx (dx φ) z + dy (dy φ) z - φ z) =
      ∫ w in Metric.ball (0 : ℂ) (1 / 4), (v w - us w) * (dx (dx phis) w + dy (dy phis) w) := by
    rw [show r / 4 = r * (1 / 4) by ring, ← mp3_cov_int_ball hr z₀ (fun z => B U z * (dx (dx φ) z + dy (dy φ) z - φ z)) (1 / 4)]
    have hrew : (fun w => r ^ 2 * (B U (z₀ + (r : ℂ) * w) * (dx (dx φ) (z₀ + (r : ℂ) * w) + dy (dy φ) (z₀ + (r : ℂ) * w) - φ (z₀ + (r : ℂ) * w)))) =
        fun w => Bs w * (dx (dx phis) w + dy (dy phis) w) - (r ^ 2 * Bs w) * phis w := funext fun w => by
      dsimp [Bs, phis]; rw [hΔ_sc w]; ring
    rw [hrew]
    exact mp3_ibp_zero hAp_cd hps_cd hω_cd hω_cs hBs_cd hphis_cd hphis_supp hAp_ne hv_harm hps_d fun w hw => by
      dsimp [ω]; rw [radCut_one_of_le (by norm_num) (by norm_num) (by simpa [Metric.mem_ball] using hw : ‖w‖ < 7 / 16).le, one_mul]
  -- Final triangle inequality!
  rw [hchg]
  have hI_vu : IntegrableOn (fun w => |v w - us w|) (Metric.ball (0 : ℂ) (1 / 4)) := by
    have hv_on : ContinuousOn v (Metric.closedBall (0 : ℂ) (1 / 4)) := fun w hw => by
      have hw5 : w ∈ Metric.ball (0 : ℂ) (5 / 16) := by
        simp only [Metric.mem_ball, dist_zero_right]
        have : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hw
        linarith only [this]
      exact (Real.continuousAt_log (norm_ne_zero_iff.mpr (hAp_ne w hw5))).comp (f := fun x => ‖Ap x‖) hAp_cd.continuous.norm.continuousAt |>.continuousWithinAt
    exact ((hv_on.sub hus_cd.continuous.continuousOn).abs.integrableOn_compact (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hvu_L1' : ∫ w in Metric.ball (0 : ℂ) (1 / 4), |v w - us w| ≤ K_v * ζ := hvu_L1
  calc |∫ w in Metric.ball (0 : ℂ) (1 / 4), (v w - us w) * (dx (dx phis) w + dy (dy phis) w)|
      ≤ ∫ w in Metric.ball (0 : ℂ) (1 / 4), |(v w - us w) * (dx (dx phis) w + dy (dy phis) w)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w in Metric.ball (0 : ℂ) (1 / 4), (r ^ 2 * M_Δ) * |v w - us w| :=
        setIntegral_mono_on
          (by
            have hv_on : ContinuousOn v (Metric.closedBall (0 : ℂ) (1 / 4)) := fun w hw => by
              have hw5 : w ∈ Metric.ball (0 : ℂ) (5 / 16) := by
                simp only [Metric.mem_ball, dist_zero_right]
                have : ‖w‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hw
                linarith only [this]
              exact (Real.continuousAt_log (norm_ne_zero_iff.mpr (hAp_ne w hw5))).comp (f := fun x => ‖Ap x‖) hAp_cd.continuous.norm.continuousAt |>.continuousWithinAt
            exact (((hv_on.sub hus_cd.continuous.continuousOn).mul
              ((contDiff_dx (contDiff_dx hphis_cd)).continuous.add (contDiff_dy (contDiff_dy hphis_cd)).continuous).continuousOn).abs.integrableOn_compact
              (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall)
          (hI_vu.const_mul (r ^ 2 * M_Δ)) measurableSet_ball fun w _ => by
            rw [abs_mul, hΔ_sc w, abs_mul, abs_of_nonneg (sq_nonneg r), mul_comm |v w - us w|]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMΔ _) (sq_nonneg r)) (abs_nonneg _)
    _ = r ^ 2 * M_Δ * ∫ w in Metric.ball (0 : ℂ) (1 / 4), |v w - us w| := integral_const_mul _ _
    _ ≤ r ^ 2 * M_Δ * (K_v * ζ) := mul_le_mul_of_nonneg_left hvu_L1' (by positivity)
    _ = K_v * r ^ 2 * ζ * M_Δ := by ring

end GeoMovingDisc
