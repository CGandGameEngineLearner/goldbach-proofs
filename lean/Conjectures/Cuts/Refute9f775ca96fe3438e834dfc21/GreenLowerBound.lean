import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangePDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangeStrong
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.PhaseAndCoulomb
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreen
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenPDE

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- 2D Laplacian operator on ℝ-valued functions on ℂ. -/
noncomputable def lap (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  dx (dx f) z + dy (dy f) z

/-- Green's second identity on ball 0 r for C^2 functions f, g. -/
lemma green_second_id_ball {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ z in ball (0 : ℂ) r, (f z * lap g z - g z * lap f z) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (dx g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ +
           dy g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) -
         g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (dx f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ +
           dy f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ)) := by
  have h1x := ibp_dx_ball hr (hf.of_le (by norm_num)) (contDiff_dx (n := 1) hg)
  have h2x := ibp_dx_ball hr (hg.of_le (by norm_num)) (contDiff_dx (n := 1) hf)
  have h1y := ibp_dy_ball hr (hf.of_le (by norm_num)) (contDiff_dy (n := 1) hg)
  have h2y := ibp_dy_ball hr (hg.of_le (by norm_num)) (contDiff_dy (n := 1) hf)
  have hic : ∀ {p q : ℂ → ℝ}, Continuous p → Continuous q →
      IntegrableOn (fun z => p z * q z) (ball (0 : ℂ) r) volume := fun hp hq =>
    ((hp.mul hq).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hfx := contDiff_dx (n := 1) hf; have hfy := contDiff_dy (n := 1) hf
  have hgx := contDiff_dx (n := 1) hg; have hgy := contDiff_dy (n := 1) hg
  have hfxx := (contDiff_dx (n := 0) hfx).continuous; have hfyy := (contDiff_dy (n := 0) hfy).continuous
  have hgxx := (contDiff_dx (n := 0) hgx).continuous; have hgyy := (contDiff_dy (n := 0) hgy).continuous
  have hL : ∫ z in ball (0 : ℂ) r, (f z * lap g z - g z * lap f z) =
      (∫ z in ball (0 : ℂ) r, (f z * dx (dx g) z + dx f z * dx g z)) -
      (∫ z in ball (0 : ℂ) r, (g z * dx (dx f) z + dx g z * dx f z)) +
      ((∫ z in ball (0 : ℂ) r, (f z * dy (dy g) z + dy f z * dy g z)) -
       (∫ z in ball (0 : ℂ) r, (g z * dy (dy f) z + dy g z * dy f z))) := by
    have i1 : IntegrableOn (fun z => f z * dx (dx g) z + dx f z * dx g z) (ball (0 : ℂ) r) volume :=
      (hic hf.continuous hgxx).add (hic hfx.continuous hgx.continuous)
    have i2 : IntegrableOn (fun z => g z * dx (dx f) z + dx g z * dx f z) (ball (0 : ℂ) r) volume :=
      (hic hg.continuous hfxx).add (hic hgx.continuous hfx.continuous)
    have i3 : IntegrableOn (fun z => f z * dy (dy g) z + dy f z * dy g z) (ball (0 : ℂ) r) volume :=
      (hic hf.continuous hgyy).add (hic hfy.continuous hgy.continuous)
    have i4 : IntegrableOn (fun z => g z * dy (dy f) z + dy g z * dy f z) (ball (0 : ℂ) r) volume :=
      (hic hg.continuous hfyy).add (hic hgy.continuous hfy.continuous)
    have i12 : IntegrableOn (fun z => (f z * dx (dx g) z + dx f z * dx g z) -
        (g z * dx (dx f) z + dx g z * dx f z)) (ball (0 : ℂ) r) volume := i1.sub i2
    have i34 : IntegrableOn (fun z => (f z * dy (dy g) z + dy f z * dy g z) -
        (g z * dy (dy f) z + dy g z * dy f z)) (ball (0 : ℂ) r) volume := i3.sub i4
    rw [← integral_sub i1 i2, ← integral_sub i3 i4, ← integral_add i12 i34]
    congr 1; funext z; unfold lap; ring
  rw [hL, h1x, h2x, h1y, h2y]
  have hce : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hb1 : IntervalIntegrable (fun θ : ℝ => f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * dx g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) volume 0 (2 * Real.pi) :=
    (((hf.continuous.mul hgx.continuous).comp hce).mul Real.continuous_cos).intervalIntegrable _ _
  have hb2 : IntervalIntegrable (fun θ : ℝ => g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * dx f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ) volume 0 (2 * Real.pi) :=
    (((hg.continuous.mul hfx.continuous).comp hce).mul Real.continuous_cos).intervalIntegrable _ _
  have hb3 : IntervalIntegrable (fun θ : ℝ => f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * dy g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) volume 0 (2 * Real.pi) :=
    (((hf.continuous.mul hgy.continuous).comp hce).mul Real.continuous_sin).intervalIntegrable _ _
  have hb4 : IntervalIntegrable (fun θ : ℝ => g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * dy f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ) volume 0 (2 * Real.pi) :=
    (((hg.continuous.mul hfy.continuous).comp hce).mul Real.continuous_sin).intervalIntegrable _ _
  rw [← mul_sub, ← mul_sub, ← mul_add,
      ← intervalIntegral.integral_sub hb1 hb2, ← intervalIntegral.integral_sub hb3 hb4,
      ← intervalIntegral.integral_add (hb1.sub hb2) (hb3.sub hb4)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ => by ring

/-- Radial Green's identity on ball 0 r for C^2 functions:
    f 0 = (1/(2π)) ∫_0^{2π} f(r e^{iθ}) dθ + (1/(2π)) ∫_{ball 0 r} log (r / ‖w‖) * (-lap f w) dw. -/
lemma green_ball_center_id {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hf : ContDiff ℝ 2 f) :
    f 0 = (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
      (1 / (2 * Real.pi)) * ∫ w in ball (0 : ℂ) r, Real.log (r / ‖w‖) * (-lap f w) := by
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∫ w in ball (0 : ℂ) r, (f w * (2 * ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) -
        ((1 / 2 : ℝ) * Real.log ((‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2))) * lap f w) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (r / (r ^ 2 + ε ^ 2)) := fun ε hε => by
    set g : ℂ → ℝ := fun w => logReg ε w - logReg ε (r : ℂ)
    have hg : ContDiff ℝ 2 g := (logReg_contDiff hε).sub contDiff_const
    have hgid := green_second_id_ball hr hf hg
    have hlap_g : ∀ w : ℂ, lap g w = 2 * ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2 := fun w => by
      have h1 : dx g = dx (logReg ε) := funext fun u => by unfold g dx; exact deriv_sub_const _
      have h2 : dy g = dy (logReg ε) := funext fun u => by unfold g dy; exact deriv_sub_const _
      unfold lap; rw [h1, h2]; exact logReg_laplacian hε w
    have hg_eq : ∀ w : ℂ, g w = (1 / 2 : ℝ) * Real.log ((‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2)) := fun w => by
      unfold g logReg
      rw [show ‖(r : ℂ)‖ = r by rw [Complex.norm_real, Real.norm_of_nonneg hr.le],
          ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
    have hg_bd : ∀ θ : ℝ, g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := fun θ => by
      rw [hg_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one,
          div_self (by positivity), Real.log_one, mul_zero]
    have hdg_bd : ∀ θ : ℝ,
        dx g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.cos θ +
        dy g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ = r / (r ^ 2 + ε ^ 2) := fun θ => by
      set w := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hdx_g : dx g w = w.re / (‖w‖ ^ 2 + ε ^ 2) := by
        rw [show dx g = dx (logReg ε) from funext fun u => by unfold g dx; exact deriv_sub_const _, logReg_dx hε]
      have hdy_g : dy g w = w.im / (‖w‖ ^ 2 + ε ^ 2) := by
        rw [show dy g = dy (logReg ε) from funext fun u => by unfold g dy; exact deriv_sub_const _, logReg_dy hε]
      have hwn : ‖w‖ = r := by
        dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre : w.re = r * Real.cos θ := by
        dsimp only [w]; rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have him : w.im = r * Real.sin θ := by
        dsimp only [w]; rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hdx_g, hdy_g, hwn, hre, him]
      have hsc := Real.cos_sq_add_sin_sq θ
      field_simp [show r ^ 2 + ε ^ 2 ≠ 0 by positivity]; nlinarith [hsc]
    simp_rw [hlap_g, hg_eq] at hgid
    rw [hgid]; congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hdg_bd θ, show (1 / 2 : ℝ) * Real.log ((‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2)) = 0 by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one,
          div_self (by positivity), Real.log_one, mul_zero], zero_mul, sub_zero]
  -- Pass to the limit ε → 0+!
  have hlap_c : Continuous (lap f) :=
    (contDiff_dx (n := 0) (contDiff_dx (n := 1) hf)).continuous.add
      (contDiff_dy (n := 0) (contDiff_dy (n := 1) hf)).continuous
  obtain ⟨ML, hML⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hlap_c.continuousOn
  have hML0 : 0 ≤ ML := le_trans (norm_nonneg _) (hML 0 (mem_closedBall_self hr.le))
  have hL1 : Tendsto (fun ε : ℝ => ∫ w in ball (0 : ℂ) r, (2 * ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) * f w)
      (𝓝[>] 0) (𝓝 (2 * Real.pi * f 0)) := by
    have ht := (tendsto_poisson_ball hr hf.continuous.continuousOn).const_mul (2 * Real.pi)
    exact ht.congr fun ε => by rw [← mul_assoc, mul_one_div_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]
  have hL2 : Tendsto (fun ε : ℝ => ∫ w in ball (0 : ℂ) r,
      ((1 / 2 : ℝ) * Real.log ((‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2))) * lap f w)
      (𝓝[>] 0) (𝓝 (∫ w in ball (0 : ℂ) r, (-Real.log (r / ‖w‖)) * lap f w)) := by
    have hfin : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall 0 r).measure_lt_top⟩
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => (Real.log (max 1 r) + 2 * ‖w - 0‖⁻¹) * ML) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hne : ∀ w : ℂ, (‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2) ≠ 0 := fun w =>
        (div_pos (by positivity) (by positivity)).ne'
      exact ((continuous_const.mul ((((continuous_norm.pow 2).add continuous_const).div_const _).log hne)).mul hlap_c).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hne : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) r)), w ≠ 0 := by
        refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_ball, hne] with w hw hne'
      have hwp : 0 < ‖w‖ := norm_pos_iff.2 hne'
      have hwr : ‖w‖ < r := by simpa [mem_ball_zero_iff] using hw
      rw [Real.norm_eq_abs, abs_mul, sub_zero]
      refine mul_le_mul ?_ (by simpa [Real.norm_eq_abs] using hML w (ball_subset_closedBall hw)) (abs_nonneg _)
        (add_nonneg (Real.log_nonneg (le_max_left 1 r)) (by positivity))
      have hle1 : (‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
      have hge : (‖w‖ / r) ^ 2 ≤ (‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hr) (by positivity)]
        have : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith
        nlinarith [sq_nonneg ε]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonpos (Real.log_nonpos (by positivity) hle1)]
      have hlog_bd : -Real.log ((‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2)) ≤ 2 * Real.log (r / ‖w‖) := by
        have := Real.log_le_log (by positivity) hge
        rw [Real.log_pow] at this
        have hinv : Real.log (‖w‖ / r) = -Real.log (r / ‖w‖) := by
          rw [← Real.log_inv, inv_div]
        push_cast at this; linarith
      have hlr : Real.log (r / ‖w‖) ≤ Real.log (max 1 r) + 2 * ‖w‖⁻¹ := by
        rw [Real.log_div hr.ne' hwp.ne']
        have h1 : Real.log r ≤ Real.log (max 1 r) := Real.log_le_log hr (le_max_right 1 r)
        have h2 : -Real.log ‖w‖ ≤ 2 * ‖w‖⁻¹ := by
          by_cases hw1 : ‖w‖ ≤ 1
          · have := abs_log_le_two_inv hwp hw1
            rw [abs_of_nonpos (Real.log_nonpos hwp.le hw1)] at this; exact this
          · push Not at hw1; linarith [Real.log_nonneg hw1.le, inv_nonneg.2 hwp.le]
        linarith
      linarith
    · exact ((integrable_const _).add ((integral_inv_norm_ball 0 hr.le).1.const_mul 2)).mul_const ML
    · have hne : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) r)), w ≠ 0 := by
        refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
      filter_upwards [hne] with w hne'
      have hwp : 0 < ‖w‖ := norm_pos_iff.2 hne'
      have hdiv_ne : (‖w‖ ^ 2 + (0 : ℝ) ^ 2) / (r ^ 2 + (0 : ℝ) ^ 2) ≠ 0 :=
        div_ne_zero (by positivity) (by positivity)
      have hden_ne : r ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
      have hc : ContinuousAt (fun ε : ℝ => ((1 / 2 : ℝ) * Real.log ((‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2))) * lap f w) 0 :=
        (continuousAt_const.mul (((continuousAt_const.add (continuousAt_id.pow 2)).div
          (continuousAt_const.add (continuousAt_id.pow 2)) hden_ne).log hdiv_ne)).mul continuousAt_const
      have h0 : (1 / 2 : ℝ) * Real.log ((‖w‖ ^ 2 + (0 : ℝ) ^ 2) / (r ^ 2 + (0 : ℝ) ^ 2)) = -Real.log (r / ‖w‖) := by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, ← div_pow, Real.log_pow]
        push_cast; rw [← Real.log_inv, inv_div]; ring
      have ht := hc.tendsto; rw [h0] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have hR_lim : Tendsto (fun ε : ℝ => r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (r / (r ^ 2 + ε ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
    have hmul_eq : ∀ ε : ℝ, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (r / (r ^ 2 + ε ^ 2)) =
        (r ^ 2 / (r ^ 2 + ε ^ 2)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := fun ε => by
      rw [intervalIntegral.integral_mul_const]; ring
    simp_rw [hmul_eq]
    have hfrac : Tendsto (fun ε : ℝ => r ^ 2 / (r ^ 2 + ε ^ 2)) (𝓝 0) (𝓝 1) := by
      have hden_ne : r ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
      have hc : ContinuousAt (fun ε : ℝ => r ^ 2 / (r ^ 2 + ε ^ 2)) 0 :=
        continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) hden_ne
      simpa [div_self (sq_pos_of_pos hr).ne'] using hc.tendsto
    simpa using (hfrac.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  have hcomb : Tendsto (fun ε : ℝ => ∫ w in ball (0 : ℂ) r, (f w * (2 * ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) -
      ((1 / 2 : ℝ) * Real.log ((‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2))) * lap f w))
      (𝓝[>] 0) (𝓝 (2 * Real.pi * f 0 - ∫ w in ball (0 : ℂ) r, (-Real.log (r / ‖w‖)) * lap f w)) := by
    refine (hL1.sub hL2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi1 : IntegrableOn (fun w => (2 * ε ^ 2 / (‖w‖ ^ 2 + ε ^ 2) ^ 2) * f w) (ball (0 : ℂ) r) volume :=
      (((continuous_const.div (((continuous_norm.pow 2).add continuous_const).pow 2) fun w =>
        (pow_pos (show 0 < ‖w‖ ^ 2 + ε ^ 2 by positivity) 2).ne').mul hf.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    have hi2 : IntegrableOn (fun w => ((1 / 2 : ℝ) * Real.log ((‖w‖ ^ 2 + ε ^ 2) / (r ^ 2 + ε ^ 2))) * lap f w) (ball (0 : ℂ) r) volume :=
      (((continuous_const.mul ((((continuous_norm.pow 2).add continuous_const).div_const _).log fun w =>
        (div_pos (show 0 < ‖w‖ ^ 2 + ε ^ 2 by positivity) (show 0 < r ^ 2 + ε ^ 2 by positivity)).ne')).mul hlap_c).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    rw [← integral_sub hi1 hi2]
    congr 1; funext w; ring
  have hcomb' := hR_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hstep ε hε).symm)
  have heq := tendsto_nhds_unique hcomb hcomb'
  have hneg : ∫ w in ball (0 : ℂ) r, (-Real.log (r / ‖w‖)) * lap f w =
      ∫ w in ball (0 : ℂ) r, Real.log (r / ‖w‖) * (-lap f w) := by
    congr 1; funext w; ring
  rw [hneg] at heq
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc f 0 = (2 * Real.pi * f 0) / (2 * Real.pi) := (mul_div_cancel_left₀ _ hpi_ne).symm
    _ = ((∫ θ in (0 : ℝ)..(2 * Real.pi), f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
          ∫ w in ball (0 : ℂ) r, Real.log (r / ‖w‖) * (-lap f w)) / (2 * Real.pi) := by congr 1; linarith
    _ = _ := by rw [add_div]; ring

/-- Exact polar integral of log (r / ‖w‖) on ball 0 r: equals π * r^2 / 2. -/
lemma integral_log_div_ball {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun w : ℂ => Real.log (r / ‖w‖)) (ball (0 : ℂ) r) volume ∧
    ∫ w in ball (0 : ℂ) r, Real.log (r / ‖w‖) = Real.pi * r ^ 2 / 2 := by
  have hnn : ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → 0 ≤ Real.log (r / ‖w‖) := fun w hw hne =>
    Real.log_nonneg ((one_le_div (norm_pos_iff.2 hne)).2 (by simpa [mem_ball_zero_iff] using hw : ‖w‖ < r).le)
  have hlint : ∫⁻ w in ball (0 : ℂ) r, ENNReal.ofReal (Real.log (r / ‖w‖)) =
      ENNReal.ofReal (Real.pi * r ^ 2 / 2) := by
    have hrad := lintegral_ball_radial 0 hr.le (g := fun t => ENNReal.ofReal (Real.log (r / t)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp (measurable_const.div measurable_id)))
    simp_rw [sub_zero] at hrad; rw [hrad]
    have hrew : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal t * ENNReal.ofReal (Real.log (r / t)) =
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t * Real.log (r / t)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => (ENNReal.ofReal_mul ht.1.le).symm
    rw [hrew]
    -- Use monotone limit ε → 0+: ∫_ε^r t log (r / t) dt = r^2 / 4 - ε^2 / 2 * log (r / ε) - ε^2 / 4 → r^2 / 4!
    have hmono_lim : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t * Real.log (r / t)) =
        ⨆ n : ℕ, ∫⁻ t in Ioo (r / ((n : ℝ) + 2)) r, ENNReal.ofReal (t * Real.log (r / t)) := by
      have hm : Monotone (fun n : ℕ => (Ioo (r / ((n : ℝ) + 2)) r).indicator (fun t => ENNReal.ofReal (t * Real.log (r / t)))) :=
        fun m n hmn t => by
          dsimp only
          by_cases ht : t ∈ Ioo (r / ((m : ℝ) + 2)) r
          · have hd : r / ((n : ℝ) + 2) ≤ r / ((m : ℝ) + 2) := div_le_div_of_nonneg_left hr.le (by positivity) (by gcongr)
            rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Ioo (r / ((n : ℝ) + 2)) r from ⟨lt_of_le_of_lt hd ht.1, ht.2⟩)]
          · rw [indicator_of_notMem ht]; exact bot_le
      have hs : ∀ t : ℝ, (Ioo (0 : ℝ) r).indicator (fun t => ENNReal.ofReal (t * Real.log (r / t))) t =
          ⨆ n : ℕ, (Ioo (r / ((n : ℝ) + 2)) r).indicator (fun t => ENNReal.ofReal (t * Real.log (r / t))) t := fun t => by
        by_cases ht : t ∈ Ioo (0 : ℝ) r
        · rw [indicator_of_mem ht]
          obtain ⟨n, hn⟩ := exists_nat_gt (r / t)
          have hdiv : r / ((n : ℝ) + 2) < t := by
            rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ ht.1).1 hn; nlinarith [ht.1]
          refine le_antisymm ?_ (iSup_le fun k => by
            by_cases hk : t ∈ Ioo (r / ((k : ℝ) + 2)) r
            · rw [indicator_of_mem hk]
            · rw [indicator_of_notMem hk]; exact bot_le)
          refine le_iSup_of_le n ?_
          rw [indicator_of_mem (show t ∈ Ioo (r / ((n : ℝ) + 2)) r from ⟨hdiv, ht.2⟩)]
        · rw [indicator_of_notMem ht]
          exact le_antisymm bot_le (iSup_le fun k => by
            have : t ∉ Ioo (r / ((k : ℝ) + 2)) r := fun h => ht ⟨lt_trans (by positivity) h.1, h.2⟩
            rw [indicator_of_notMem this])
      rw [← lintegral_indicator measurableSet_Ioo]
      simp_rw [hs]
      rw [lintegral_iSup (f := fun n t => (Ioo (r / ((n : ℝ) + 2)) r).indicator (fun t => ENNReal.ofReal (t * Real.log (r / t))) t)
            (fun n => (ENNReal.measurable_ofReal.comp (measurable_id.mul (Real.measurable_log.comp (measurable_const.div measurable_id)))).indicator measurableSet_Ioo) hm]
      congr 1; funext n; exact lintegral_indicator measurableSet_Ioo _
    rw [hmono_lim]
    have hval : ∀ n : ℕ, ∫⁻ t in Ioo (r / ((n : ℝ) + 2)) r, ENNReal.ofReal (t * Real.log (r / t)) =
        ENNReal.ofReal (r ^ 2 / 4 - (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4)) := fun n => by
      set ε := r / ((n : ℝ) + 2)
      have hε0 : 0 < ε := by positivity
      have hεr : ε < r := div_lt_self hr (by linarith)
      have hc : ContinuousOn (fun t : ℝ => t * Real.log (r / t)) (Icc ε r) := fun t ht =>
        (continuousAt_id.mul ((continuousAt_const.div continuousAt_id (by linarith [ht.1] : t ≠ 0)).log
          (div_ne_zero hr.ne' (by linarith [ht.1])))).continuousWithinAt
      have hi : IntegrableOn (fun t : ℝ => t * Real.log (r / t)) (Ioo ε r) volume :=
        (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hi
            (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
              mul_nonneg (lt_trans hε0 ht.1).le (Real.log_nonneg ((one_le_div (lt_trans hε0 ht.1)).2 ht.2.le))),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεr.le]
      have hhd : ∀ t ∈ uIcc ε r, HasDerivAt (fun u : ℝ => u ^ 2 * (Real.log (r / u) / 2 + 1 / 4))
          (t * Real.log (r / t)) t := fun t ht => by
        have htp : 0 < t := lt_of_lt_of_le hε0 (by rw [uIcc_of_le hεr.le] at ht; exact ht.1)
        have hlog_d : HasDerivAt (fun u : ℝ => Real.log (r / u)) (-t⁻¹) t := by
          have hev : (fun u : ℝ => Real.log (r / u)) =ᶠ[𝓝 t] fun u : ℝ => Real.log r - Real.log u :=
            Filter.eventually_of_mem (Ioi_mem_nhds htp) fun u (hu : 0 < u) => Real.log_div hr.ne' hu.ne'
          exact ((hasDerivAt_const t (Real.log r)).sub (Real.hasDerivAt_log htp.ne')).congr_of_eventuallyEq hev
            |>.congr_deriv (by ring)
        exact ((hasDerivAt_pow 2 t).mul ((hlog_d.div_const 2).add_const _)).congr_deriv (by field_simp [htp.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hc.intervalIntegrable_of_Icc hεr.le),
          div_self hr.ne', Real.log_one]; congr 1; ring
    simp_rw [hval]
    have hsup_eq : (⨆ n : ℕ, ENNReal.ofReal (r ^ 2 / 4 -
        (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4))) = ENNReal.ofReal (r ^ 2 / 4) := by
      refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_) ?_
      · have hε0 : 0 < r / ((n : ℝ) + 2) := by positivity
        have hl : 0 ≤ Real.log (r / (r / ((n : ℝ) + 2))) :=
          Real.log_nonneg ((one_le_div hε0).2 (div_le_self hr.le (by linarith)))
        have : 0 ≤ (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4) := by positivity
        linarith
      · refine ENNReal.ofReal_le_of_le_toReal (by
          -- Direct tendsto: (1/((n+2)^2)) * (log (n+2) / 2 + 1/4) ≤ 2 / (n+2) → 0!
          have ht : Tendsto (fun n : ℕ => r ^ 2 / 4 -
              (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4)) atTop (𝓝 (r ^ 2 / 4)) := by
            have hz : Tendsto (fun n : ℕ => r ^ 2 * (2 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
              have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
                tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
              simpa using (tendsto_const_nhds (x := (2 : ℝ)).div_atTop h1).const_mul (r ^ 2)
            have hnn : ∀ n : ℕ, 0 ≤ (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4) := fun n => by
              have hε0 : 0 < r / ((n : ℝ) + 2) := by positivity
              have hl : 0 ≤ Real.log (r / (r / ((n : ℝ) + 2))) :=
                Real.log_nonneg ((one_le_div hε0).2 (div_le_self hr.le (by linarith)))
              positivity
            have hup : ∀ n : ℕ, (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4) ≤
                r ^ 2 * (2 / ((n : ℝ) + 2)) := fun n => by
              have hq : r / (r / ((n : ℝ) + 2)) = (n : ℝ) + 2 := by field_simp [hr.ne']
              rw [hq]
              have hl : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
                have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2); linarith
              have : Real.log ((n : ℝ) + 2) / 2 + 1 / 4 ≤ 2 * ((n : ℝ) + 2) := by linarith
              calc (r / ((n : ℝ) + 2)) ^ 2 * (Real.log ((n : ℝ) + 2) / 2 + 1 / 4)
                  ≤ (r / ((n : ℝ) + 2)) ^ 2 * (2 * ((n : ℝ) + 2)) := by gcongr
                _ = r ^ 2 * (2 / ((n : ℝ) + 2)) := by field_simp
            simpa using tendsto_const_nhds.sub (squeeze_zero hnn hup hz)
          have htE : Tendsto (fun n : ℕ => ENNReal.ofReal (r ^ 2 / 4 -
              (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4))) atTop
              (𝓝 (ENNReal.ofReal (r ^ 2 / 4))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
          have hle : ∀ n : ℕ, ENNReal.ofReal (r ^ 2 / 4 -
              (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4)) ≤
              ⨆ k : ℕ, ENNReal.ofReal (r ^ 2 / 4 -
                (r / ((k : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((k : ℝ) + 2))) / 2 + 1 / 4)) :=
            fun n => le_iSup (fun k : ℕ => ENNReal.ofReal (r ^ 2 / 4 -
              (r / ((k : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((k : ℝ) + 2))) / 2 + 1 / 4))) n
          have hfin : (⨆ k : ℕ, ENNReal.ofReal (r ^ 2 / 4 -
              (r / ((k : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((k : ℝ) + 2))) / 2 + 1 / 4))) ≠ ⊤ := by
            refine ne_top_of_le_ne_top (b := ENNReal.ofReal (r ^ 2 / 4)) ENNReal.ofReal_ne_top (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_)
            have hε0 : 0 < r / ((n : ℝ) + 2) := by positivity
            have hl : 0 ≤ Real.log (r / (r / ((n : ℝ) + 2))) :=
              Real.log_nonneg ((one_le_div hε0).2 (div_le_self hr.le (by linarith)))
            have : 0 ≤ (r / ((n : ℝ) + 2)) ^ 2 * (Real.log (r / (r / ((n : ℝ) + 2))) / 2 + 1 / 4) := by positivity
            linarith
          have := ENNReal.toReal_mono hfin (le_of_tendsto htE (Eventually.of_forall hle))
          simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ 2 / 4)] using this)
    rw [hsup_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hm : AEStronglyMeasurable (fun w : ℂ => Real.log (r / ‖w‖)) (volume.restrict (ball (0 : ℂ) r)) :=
    (Real.measurable_log.comp (measurable_const.div measurable_norm)).aestronglyMeasurable
  have hae_nn : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) r)), 0 ≤ Real.log (r / ‖w‖) := by
    have hne : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) r)), w ≠ 0 := by
      refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_ball, hne] with w hw hne'
    exact hnn w hw hne'
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∫⁻ w in ball (0 : ℂ) r, ‖Real.log (r / ‖w‖)‖ₑ =
        ∫⁻ w in ball (0 : ℂ) r, ENNReal.ofReal (Real.log (r / ‖w‖)) :=
      lintegral_congr_ae (by filter_upwards [hae_nn] with w hw; exact Real.eNorm_eq_ofReal hw)
    rw [heq, hlint]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hae_nn hm, hlint, ENNReal.toReal_ofReal (by positivity)]

/-- Kelvin inversion ι z = 1 / conj z for z ≠ 0. -/
noncomputable def kelvin (z : ℂ) : ℂ := 1 / starRingEnd ℂ z

lemma kelvin_contDiffAt {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ 2 kelvin z := by
  have hcz : starRingEnd ℂ z ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hz
  have hinv : ContDiffAt ℝ 2 (fun w : ℂ => (starRingEnd ℂ w)⁻¹) z := by
    have hconj : ContDiffAt ℝ 2 (starRingEnd ℂ : ℂ → ℂ) z := Complex.conjCLE.contDiff.contDiffAt
    exact (contDiffAt_inv (𝕜 := ℝ) (x := starRingEnd ℂ z) hcz).comp z hconj
  rw [show kelvin = fun w : ℂ => (starRingEnd ℂ w)⁻¹ from funext fun w => one_div _]
  exact hinv

lemma kelvin_norm {z : ℂ} : ‖kelvin z‖ = ‖z‖⁻¹ := by
  unfold kelvin; rw [one_div, norm_inv, Complex.norm_conj]

lemma kelvin_eq_self {z : ℂ} (hz : ‖z‖ = 1) : kelvin z = z := by
  unfold kelvin
  have hprod : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hne : starRingEnd ℂ z ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 (fun h => by rw [h, norm_zero] at hz; norm_num at hz)
  exact (div_eq_iff hne).2 hprod.symm

private lemma kelvin_hasDerivAt_x {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun t : ℝ => kelvin (w + (t : ℂ))) (-(1 / starRingEnd ℂ w ^ 2)) 0 := by
  have hcw : starRingEnd ℂ w ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hw
  have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (w + (t : ℂ))) (1 : ℂ) 0 := by
    have : (fun t : ℝ => starRingEnd ℂ (w + (t : ℂ))) = fun t : ℝ => starRingEnd ℂ w + (t : ℂ) :=
      funext fun t => by simp
    rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (starRingEnd ℂ w)
  exact ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).div hc (by simpa using hcw)).congr_deriv (by simp; ring)

private lemma kelvin_hasDerivAt_y {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun t : ℝ => kelvin (w + Complex.I * (t : ℂ))) (Complex.I / starRingEnd ℂ w ^ 2) 0 := by
  have hcw : starRingEnd ℂ w ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hw
  have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (w + Complex.I * (t : ℂ))) (-Complex.I) 0 := by
    have : (fun t : ℝ => starRingEnd ℂ (w + Complex.I * (t : ℂ))) = fun t : ℝ => starRingEnd ℂ w + (-Complex.I) * (t : ℂ) :=
      funext fun t => by simp
    rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-Complex.I)).const_add (starRingEnd ℂ w)
  exact ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).div hc (by simpa using hcw)).congr_deriv (by simp)

private lemma dxx_eq_snd_fderiv {f : ℂ → ℝ} {w : ℂ} (hf : ContDiffAt ℝ 2 f w) :
    dx (dx f) w = fderiv ℝ (fderiv ℝ f) w 1 1 := by
  have h2f : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : dx f =ᶠ[𝓝 w] fun u => fderiv ℝ f u 1 :=
    Filter.eventually_of_mem (hf.eventually (by simp)) fun u (hu : ContDiffAt ℝ 2 f u) =>
      dx_eq_fderiv (hu.differentiableAt (by norm_num))
  have ht : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add w
  have heq : (fun t : ℝ => dx f (w + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => fderiv ℝ f (w + (t : ℂ)) 1 :=
    ht.eventually hev
  have hdx_eq' : dx (dx f) w = dx (fun u => fderiv ℝ f u 1) w := by
    change deriv (fun t : ℝ => dx f (w + (t : ℂ))) 0 = _
    rw [heq.deriv_eq]; rfl
  rw [hdx_eq', dx_eq_fderiv (h2f.clm_apply (differentiableAt_const (1 : ℂ)))]
  simp [fderiv_clm_apply h2f (differentiableAt_const (1 : ℂ))]

private lemma dyy_eq_snd_fderiv {f : ℂ → ℝ} {w : ℂ} (hf : ContDiffAt ℝ 2 f w) :
    dy (dy f) w = fderiv ℝ (fderiv ℝ f) w Complex.I Complex.I := by
  have h2f : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : dy f =ᶠ[𝓝 w] fun u => fderiv ℝ f u Complex.I :=
    Filter.eventually_of_mem (hf.eventually (by simp)) fun u (hu : ContDiffAt ℝ 2 f u) =>
      dy_eq_fderiv (hu.differentiableAt (by norm_num))
  have ht : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add w
  have heq : (fun t : ℝ => dy f (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => fderiv ℝ f (w + Complex.I * (t : ℂ)) Complex.I :=
    ht.eventually hev
  have hdy_eq' : dy (dy f) w = dy (fun u => fderiv ℝ f u Complex.I) w := by
    change deriv (fun t : ℝ => dy f (w + Complex.I * (t : ℂ))) 0 = _
    rw [heq.deriv_eq]; rfl
  rw [hdy_eq', dy_eq_fderiv (h2f.clm_apply (differentiableAt_const Complex.I))]
  simp [fderiv_clm_apply h2f (differentiableAt_const Complex.I)]

lemma kelvin_laplacian {f : ℂ → ℝ} {z : ℂ} (hz : z ≠ 0) (hf : ContDiffAt ℝ 2 f (kelvin z)) :
    lap (fun w => f (kelvin w)) z = ‖z‖⁻¹ ^ 4 * lap f (kelvin z) := by
  have hcz : starRingEnd ℂ z ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hz
  have hkd_x := @kelvin_hasDerivAt_x
  have hkd_y := @kelvin_hasDerivAt_y
  have hev_cd : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ ContDiffAt ℝ 2 f (kelvin w) :=
    Filter.inter_mem (isOpen_ne.mem_nhds hz)
      ((kelvin_contDiffAt hz).continuousAt.eventually (hf.eventually (by simp)))
  have hdx_eq : ∀ᶠ w in 𝓝 z, dx (fun u => f (kelvin u)) w =
      fderiv ℝ f (kelvin w) (-(1 / starRingEnd ℂ w ^ 2)) := by
    filter_upwards [hev_cd] with w hw
    have hdf : HasFDerivAt f (fderiv ℝ f (kelvin (w + ((0 : ℝ) : ℂ)))) (kelvin (w + ((0 : ℝ) : ℂ))) := by
      have := (hw.2.differentiableAt (by norm_num)).hasFDerivAt
      simpa only [Complex.ofReal_zero, add_zero] using this
    have hc := hdf.comp_hasDerivAt (0 : ℝ) (hkd_x hw.1)
    have hval := hc.deriv
    unfold dx; simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using hval
  have hdy_eq : ∀ᶠ w in 𝓝 z, dy (fun u => f (kelvin u)) w =
      fderiv ℝ f (kelvin w) (Complex.I / starRingEnd ℂ w ^ 2) := by
    filter_upwards [hev_cd] with w hw
    have hdf : HasFDerivAt f (fderiv ℝ f (kelvin (w + Complex.I * ((0 : ℝ) : ℂ)))) (kelvin (w + Complex.I * ((0 : ℝ) : ℂ))) := by
      have := (hw.2.differentiableAt (by norm_num)).hasFDerivAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using this
    have hc := hdf.comp_hasDerivAt (0 : ℝ) (hkd_y hw.1)
    have hval := hc.deriv
    unfold dy; simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, add_zero] using hval
  set a : ℂ := -(1 / starRingEnd ℂ z ^ 2)
  set b : ℂ := Complex.I / starRingEnd ℂ z ^ 2
  have hda_x : HasDerivAt (fun t : ℝ => -(1 / starRingEnd ℂ (z + (t : ℂ)) ^ 2)) (2 / starRingEnd ℂ z ^ 3) 0 := by
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (z + (t : ℂ))) (1 : ℂ) 0 := by
      rw [show (fun t : ℝ => starRingEnd ℂ (z + (t : ℂ))) = fun t : ℝ => starRingEnd ℂ z + (t : ℂ) from funext fun t => by simp]
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (starRingEnd ℂ z)
    have hpow : HasDerivAt (fun t : ℝ => starRingEnd ℂ (z + (t : ℂ)) ^ 2) (2 * starRingEnd ℂ z) 0 :=
      (hc.pow 2).congr_deriv (by simp)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).div hpow (by simpa using pow_ne_zero 2 hcz)).neg.congr_deriv
      (by simp only [Complex.ofReal_zero, add_zero]; field_simp [hcz]; ring)
  have hdb_y : HasDerivAt (fun t : ℝ => Complex.I / starRingEnd ℂ (z + Complex.I * (t : ℂ)) ^ 2) (-(2 / starRingEnd ℂ z ^ 3)) 0 := by
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (z + Complex.I * (t : ℂ))) (-Complex.I) 0 := by
      rw [show (fun t : ℝ => starRingEnd ℂ (z + Complex.I * (t : ℂ))) = fun t : ℝ => starRingEnd ℂ z + (-Complex.I) * (t : ℂ) from funext fun t => by simp]
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-Complex.I)).const_add (starRingEnd ℂ z)
    have hpow : HasDerivAt (fun t : ℝ => starRingEnd ℂ (z + Complex.I * (t : ℂ)) ^ 2) (-2 * Complex.I * starRingEnd ℂ z) 0 :=
      (hc.pow 2).congr_deriv (by simp; ring)
    exact ((hasDerivAt_const (0 : ℝ) Complex.I).div hpow (by simpa using pow_ne_zero 2 hcz)).congr_deriv
      (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; field_simp [hcz]; rw [Complex.I_sq]; ring)
  have h2f : DifferentiableAt ℝ (fderiv ℝ f) (kelvin z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2f_hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (kelvin z)) (kelvin z) := h2f.hasFDerivAt
  have hkx0 : HasDerivAt (fun t : ℝ => kelvin (z + (t : ℂ))) a 0 := hkd_x hz
  have hky0 : HasDerivAt (fun t : ℝ => kelvin (z + Complex.I * (t : ℂ))) b 0 := hkd_y hz
  have hL_x : HasDerivAt (fun t : ℝ => fderiv ℝ f (kelvin (z + (t : ℂ))))
      ((fderiv ℝ (fderiv ℝ f) (kelvin z)) a) 0 := by
    have h2' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (kelvin z)) (kelvin (z + ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, add_zero] using h2f_hd
    exact h2'.comp_hasDerivAt (0 : ℝ) hkx0
  have hL_y : HasDerivAt (fun t : ℝ => fderiv ℝ f (kelvin (z + Complex.I * (t : ℂ))))
      ((fderiv ℝ (fderiv ℝ f) (kelvin z)) b) 0 := by
    have h2' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (kelvin z)) (kelvin (z + Complex.I * ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h2f_hd
    exact h2'.comp_hasDerivAt (0 : ℝ) hky0
  have hd_xx : dx (dx (fun u => f (kelvin u))) z =
      fderiv ℝ (fderiv ℝ f) (kelvin z) a a + fderiv ℝ f (kelvin z) (2 / starRingEnd ℂ z ^ 3) := by
    have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
    have heq_x : (fun t : ℝ => dx (fun u => f (kelvin u)) (z + (t : ℂ))) =ᶠ[𝓝 0]
        fun t : ℝ => fderiv ℝ f (kelvin (z + (t : ℂ))) (-(1 / starRingEnd ℂ (z + (t : ℂ)) ^ 2)) :=
      ht.eventually hdx_eq
    change deriv (fun t : ℝ => dx (fun u => f (kelvin u)) (z + (t : ℂ))) 0 = _
    rw [heq_x.deriv_eq]
    have hclm := hL_x.clm_apply hda_x
    have hval := hclm.deriv
    simpa only [Complex.ofReal_zero, add_zero] using hval
  have hd_yy : dy (dy (fun u => f (kelvin u))) z =
      fderiv ℝ (fderiv ℝ f) (kelvin z) b b + fderiv ℝ f (kelvin z) (-(2 / starRingEnd ℂ z ^ 3)) := by
    have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
    have heq_y : (fun t : ℝ => dy (fun u => f (kelvin u)) (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0]
        fun t : ℝ => fderiv ℝ f (kelvin (z + Complex.I * (t : ℂ))) (Complex.I / starRingEnd ℂ (z + Complex.I * (t : ℂ)) ^ 2) :=
      ht.eventually hdy_eq
    change deriv (fun t : ℝ => dy (fun u => f (kelvin u)) (z + Complex.I * (t : ℂ))) 0 = _
    rw [heq_y.deriv_eq]
    have hclm := hL_y.clm_apply hdb_y
    have hval := hclm.deriv
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hval
  -- Notice b = -I * a (rotation by -π/2!), so B(a, a) + B(b, b) = ‖a‖^2 * (B(1, 1) + B(I, I)) = ‖z‖⁻¹^4 * lap f (kelvin z)!
  unfold lap; rw [hd_xx, hd_yy, add_add_add_comm, ← map_add, add_neg_cancel, map_zero, add_zero]
  set B := fderiv ℝ (fderiv ℝ f) (kelvin z)
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have hba : b = -Complex.I * a := by unfold a b; ring
  have hB_exp : ∀ v : ℂ, B v v = v.re ^ 2 * B 1 1 + 2 * v.re * v.im * B 1 Complex.I + v.im ^ 2 * B Complex.I Complex.I := fun v => by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hsym.eq Complex.I 1]; ring
  rw [hB_exp a, hB_exp b, hba]
  have ha_sq : a.re ^ 2 + a.im ^ 2 = ‖z‖⁻¹ ^ 4 := by
    rw [← norm_sq_eq_re_im]; unfold a
    rw [norm_neg, one_div, norm_inv, norm_pow, Complex.norm_conj]; ring
  have h1 : B 1 1 = dx (dx f) (kelvin z) := (dxx_eq_snd_fderiv hf).symm
  have h2 : B Complex.I Complex.I = dy (dy f) (kelvin z) := (dyy_eq_snd_fderiv hf).symm
  rw [← h1, ← h2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  rw [← ha_sq]; ring

end SingleWellRefute
