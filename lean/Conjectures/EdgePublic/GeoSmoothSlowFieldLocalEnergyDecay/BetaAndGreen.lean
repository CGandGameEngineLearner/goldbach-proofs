import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.Defs

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-! ### Polar coordinates and Green's theorem on any disc `B_R(x)` -/

lemma polar_symm_eq_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

lemma polar_integrableOn_of_integrable {f : ℂ → ℝ} (hf : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) polarCoord.target := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      (volume.restrict polarCoord.target) := by
    obtain ⟨g, hg_meas, hfg⟩ := hf.aestronglyMeasurable
    let N : Set ℂ := {z | f z ≠ g z}
    have hN0 : volume N = 0 := ae_iff.mp hfg
    obtain ⟨M, hNM, hM_meas, hM0⟩ := exists_measurable_superset_of_null hN0
    have hps_cont : Continuous Complex.polarCoord.symm :=
      Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
    have hfun_meas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 • M.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const.indicator hM_meas).comp hps_cont.measurable)
    have hl : (∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • M.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p)) = 0 := by
      rw [Complex.lintegral_comp_polarCoord_symm, lintegral_indicator hM_meas]; simp [hM0]
    have hae_eq : (fun p : ℝ × ℝ => f (Complex.polarCoord.symm p)) =ᵐ[volume.restrict polarCoord.target]
        fun p : ℝ × ℝ => g (Complex.polarCoord.symm p) := by
      have h0 := (lintegral_eq_zero_iff hfun_meas).mp hl
      filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet, h0] with p hp hval
      have hpos : ENNReal.ofReal p.1 ≠ 0 := (ENNReal.ofReal_pos.mpr hp.1).ne'
      have hind0 : M.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) = 0 := by
        simpa [smul_eq_mul, hpos] using hval
      have hnotM : Complex.polarCoord.symm p ∉ M := fun hmem => by
        rw [Set.indicator_of_mem hmem] at hind0; exact one_ne_zero hind0
      exact not_not.mp fun hne => hnotM (hNM hne)
    exact (continuous_fst.aestronglyMeasurable).smul
      ((hg_meas.comp_measurable hps_cont.measurable).aestronglyMeasurable.congr hae_eq.symm)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlin : (∫⁻ p in polarCoord.target, ‖p.1 • f (Complex.polarCoord.symm p)‖ₑ) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg hp.1.le]; rfl
  rw [hlin, Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)]
  exact hf.hasFiniteIntegral

lemma polar_integral_eq {f : ℂ → ℝ} (hf : Integrable f) :
    (∫ z : ℂ, f z) = ∫ r in Ioi (0 : ℝ), r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [← Complex.integral_comp_polarCoord_symm f]
  have hset : (polarCoord.target : Set (ℝ × ℝ)) = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [hset, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod _ (polar_integrableOn_of_integrable hf)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have h1 : (∫ θ in Ioo (-Real.pi) Real.pi, r • f (Complex.polarCoord.symm (r, θ))) =
      r * ∫ θ in Ioo (-Real.pi) Real.pi, f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [smul_eq_mul, polar_symm_eq_exp]
  rw [h1]; congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hper : Function.Periodic (fun θ : ℝ => f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (2 * Real.pi) := by
    intro θ; dsimp only
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hsh := hper.intervalIntegral_add_eq (-Real.pi) 0
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hsh

lemma ball_integral_polar {f : ℂ → ℝ} {x : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (Metric.closedBall x R)) :
    (∫ z in Metric.ball x R, f z) =
    ∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  have hshift : (∫ z in Metric.ball x R, f z) = ∫ w in Metric.ball (0 : ℂ) R, f (x + w) := by
    have hpre : (fun w : ℂ => x + w) ⁻¹' Metric.ball x R = Metric.ball (0 : ℂ) R := by
      ext w; simp [Metric.mem_ball, dist_eq_norm]
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun z => (Metric.ball x R).indicator f z) x]
    congr 1; funext w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) R
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (by rwa [← hpre] at hw)]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (by rwa [← hpre] at hw)]
  rw [hshift]
  let g : ℂ → ℝ := (Metric.ball (0 : ℂ) R).indicator (fun w => f (x + w))
  have hg_int : Integrable g := by
    have hfc : ContinuousOn (fun w : ℂ => f (x + w)) (Metric.closedBall (0 : ℂ) R) :=
      hf.comp (continuous_const.add continuous_id).continuousOn fun w hw => by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    exact ((hfc.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
  rw [show (∫ w in Metric.ball (0 : ℂ) R, f (x + w)) = ∫ w : ℂ, g w from
    (integral_indicator measurableSet_ball).symm, polar_integral_eq hg_int]
  have hsplit : (∫ r in Ioi (0 : ℝ), r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      ∫ r in Ioo (0 : ℝ) R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    congr 1; funext r
    by_cases hr : r ∈ Ioo (0 : ℝ) R
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr.1)]
      congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      have hmem : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) R := by
        simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, hr.2]
      exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hr]
      by_cases hpos : 0 < r
      · rw [Set.indicator_of_mem hpos]
        have hge : R ≤ r := by by_contra hlt; exact hr ⟨hpos, lt_of_not_ge hlt⟩
        have h0 : ∀ θ : ℝ, g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0 := fun θ => by
          have hnm : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∉ Metric.ball (0 : ℂ) R := by
            simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, not_lt, hge]
          exact Set.indicator_of_notMem hnm _
        simp_rw [h0, intervalIntegral.integral_zero, mul_zero]
      · rw [Set.indicator_of_notMem hpos]
  rw [hsplit, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]

/-! ### Green's theorem on `B_R(0)` (reused from M134) -/

private def polarPt (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

private lemma exp_I_re (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re]

private lemma exp_I_im (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_im]

private lemma polarPt_dr (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => polarPt s θ) (Complex.exp (Complex.I * (θ : ℂ))) r := by
  simpa [polarPt] using (hasDerivAt_id r).ofReal_comp.mul_const (Complex.exp (Complex.I * (θ : ℂ)))

private lemma polarPt_dθ (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => polarPt r t) ((r : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h1 := (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).cexp.const_mul (r : ℂ))
  simpa [polarPt, mul_assoc, mul_left_comm, mul_comm] using h1

private lemma dx_eq_fderiv2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    dx f z = fderiv ℝ f z 1 :=
  deriv_x_eq_fderiv (hf.differentiable (by norm_num)) z

private lemma dy_eq_fderiv2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    dy f z = fderiv ℝ f z Complex.I :=
  deriv_y_eq_fderiv (hf.differentiable (by norm_num)) z

private lemma fderiv_apply_complex {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z d : ℂ) :
    fderiv ℝ f z d = d.re * dx f z + d.im * dy f z := by
  rw [dx_eq_fderiv2 hf z, dy_eq_fderiv2 hf z]
  have hde : d = d.re • (1 : ℂ) + d.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hde]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma comp_polarPt_dr {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => f (polarPt s θ))
      (Real.cos θ * dx f (polarPt r θ) + Real.sin θ * dy f (polarPt r θ)) r := by
  have h1 := ((hf.differentiable (by norm_num)) (polarPt r θ)).hasFDerivAt.comp_hasDerivAt r (polarPt_dr r θ)
  exact h1.congr_deriv (by rw [fderiv_apply_complex hf, exp_I_re, exp_I_im])

private lemma comp_polarPt_dθ {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => f (polarPt r t))
      (-r * Real.sin θ * dx f (polarPt r θ) + r * Real.cos θ * dy f (polarPt r θ)) θ := by
  have h1 := ((hf.differentiable (by norm_num)) (polarPt r θ)).hasFDerivAt.comp_hasDerivAt θ (polarPt_dθ r θ)
  refine h1.congr_deriv ?_
  rw [fderiv_apply_complex hf]
  have hre : ((r : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))).re = -r * Real.sin θ := by
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, exp_I_im]; ring
  have him : ((r : ℂ) * Complex.I * Complex.exp (Complex.I * (θ : ℂ))).im = r * Real.cos θ := by
    rw [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, exp_I_re]
  rw [hre, him]

private def greenTang (P Q : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  -P (polarPt r θ) * Real.sin θ + Q (polarPt r θ) * Real.cos θ

private def greenDTang (P Q : ℂ → ℝ) (s θ : ℝ) : ℝ :=
  greenTang P Q s θ + s * (-(Real.cos θ * dx P (polarPt s θ) + Real.sin θ * dy P (polarPt s θ)) * Real.sin θ +
    (Real.cos θ * dx Q (polarPt s θ) + Real.sin θ * dy Q (polarPt s θ)) * Real.cos θ)

private def greenDRad (P Q : ℂ → ℝ) (r θ : ℝ) : ℝ :=
  (-r * Real.sin θ * dx P (polarPt r θ) + r * Real.cos θ * dy P (polarPt r θ)) * Real.cos θ -
    P (polarPt r θ) * Real.sin θ +
   ((-r * Real.sin θ * dx Q (polarPt r θ) + r * Real.cos θ * dy Q (polarPt r θ)) * Real.sin θ +
    Q (polarPt r θ) * Real.cos θ)

private lemma continuous_dx2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (dx f) := by
  have : dx f = fun z => fderiv ℝ f z 1 := funext (dx_eq_fderiv2 hf)
  rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hf.continuous_fderiv (by norm_num))

private lemma continuous_dy2 {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (dy f) := by
  have : dy f = fun z => fderiv ℝ f z Complex.I := funext (dy_eq_fderiv2 hf)
  rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hf.continuous_fderiv (by norm_num))

private lemma continuous_polarPt : Continuous (fun p : ℝ × ℝ => polarPt p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))

private lemma continuous_polarPt_r (r : ℝ) : Continuous (polarPt r) :=
  continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma green_tang_dr {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => s * greenTang P Q s θ) (greenDTang P Q r θ) r := by
  have hp : HasDerivAt (fun s : ℝ => -P (polarPt s θ) * Real.sin θ)
      (-(Real.cos θ * dx P (polarPt r θ) + Real.sin θ * dy P (polarPt r θ)) * Real.sin θ) r :=
    (comp_polarPt_dr hP r θ).neg.mul_const (Real.sin θ)
  have hq : HasDerivAt (fun s : ℝ => Q (polarPt s θ) * Real.cos θ)
      ((Real.cos θ * dx Q (polarPt r θ) + Real.sin θ * dy Q (polarPt r θ)) * Real.cos θ) r :=
    (comp_polarPt_dr hQ r θ).mul_const (Real.cos θ)
  exact ((hasDerivAt_id r).mul (hp.add hq)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp only [greenTang, Pi.mul_apply, Pi.add_apply, id_eq]) |>.congr_deriv
    (by simp only [greenDTang, greenTang, Pi.add_apply, id_eq]; ring)

private lemma green_rad_ftc {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), greenDRad P Q r θ) = 0 := by
  let rad : ℝ → ℝ := fun θ => P (polarPt r θ) * Real.cos θ + Q (polarPt r θ) * Real.sin θ
  have hpr : Continuous (polarPt r) := continuous_polarPt_r r
  have h1 : Continuous (fun θ : ℝ => (-r * Real.sin θ * dx P (polarPt r θ) + r * Real.cos θ * dy P (polarPt r θ)) * Real.cos θ) :=
    (((continuous_const.mul Real.continuous_sin).mul ((continuous_dx2 hP).comp hpr)).add
      ((continuous_const.mul Real.continuous_cos).mul ((continuous_dy2 hP).comp hpr))).mul Real.continuous_cos
  have h2 : Continuous (fun θ : ℝ => P (polarPt r θ) * Real.sin θ) := (hP.continuous.comp hpr).mul Real.continuous_sin
  have h3 : Continuous (fun θ : ℝ => (-r * Real.sin θ * dx Q (polarPt r θ) + r * Real.cos θ * dy Q (polarPt r θ)) * Real.sin θ) :=
    (((continuous_const.mul Real.continuous_sin).mul ((continuous_dx2 hQ).comp hpr)).add
      ((continuous_const.mul Real.continuous_cos).mul ((continuous_dy2 hQ).comp hpr))).mul Real.continuous_sin
  have h4 : Continuous (fun θ : ℝ => Q (polarPt r θ) * Real.cos θ) := (hQ.continuous.comp hpr).mul Real.continuous_cos
  have hcd : Continuous (greenDRad P Q r) := (h1.sub h2).add (h3.add h4)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := rad) (fun θ _ => by
    have hp := (comp_polarPt_dθ hP r θ).mul (Real.hasDerivAt_cos θ)
    have hq := (comp_polarPt_dθ hQ r θ).mul (Real.hasDerivAt_sin θ)
    exact (hp.add hq).congr_deriv (by dsimp [greenDRad]; ring)) (hcd.intervalIntegrable _ _)]
  have heq : rad (2 * Real.pi) = rad 0 := by
    dsimp only [rad, polarPt]
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, show ((0 : ℝ) : ℂ) = 0 by simp, mul_zero, Complex.exp_zero,
      Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  rw [heq, sub_self]

private lemma greenDTang_continuous {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) :
    Continuous (fun p : ℝ × ℝ => greenDTang P Q p.1 p.2) := by
  have h1 := ((hP.continuous.comp continuous_polarPt).neg.mul (Real.continuous_sin.comp continuous_snd)).add
    ((hQ.continuous.comp continuous_polarPt).mul (Real.continuous_cos.comp continuous_snd))
  have h2 := ((Real.continuous_cos.comp continuous_snd).mul ((continuous_dx2 hP).comp continuous_polarPt)).add
    ((Real.continuous_sin.comp continuous_snd).mul ((continuous_dy2 hP).comp continuous_polarPt))
  have h3 := ((Real.continuous_cos.comp continuous_snd).mul ((continuous_dx2 hQ).comp continuous_polarPt)).add
    ((Real.continuous_sin.comp continuous_snd).mul ((continuous_dy2 hQ).comp continuous_polarPt))
  exact h1.add (continuous_fst.mul ((h2.neg.mul (Real.continuous_sin.comp continuous_snd)).add
    (h3.mul (Real.continuous_cos.comp continuous_snd))))

private lemma greenDTang_continuous_r {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r : ℝ) :
    Continuous (greenDTang P Q r) := by
  have hpr : Continuous (polarPt r) := continuous_polarPt_r r
  have h1 := ((hP.continuous.comp hpr).neg.mul Real.continuous_sin).add
    ((hQ.continuous.comp hpr).mul Real.continuous_cos)
  have h2 := (Real.continuous_cos.mul ((continuous_dx2 hP).comp hpr)).add
    (Real.continuous_sin.mul ((continuous_dy2 hP).comp hpr))
  have h3 := (Real.continuous_cos.mul ((continuous_dx2 hQ).comp hpr)).add
    (Real.continuous_sin.mul ((continuous_dy2 hQ).comp hpr))
  exact h1.add (continuous_const.mul ((h2.neg.mul Real.continuous_sin).add (h3.mul Real.continuous_cos)))

private lemma greenTang_continuous_r {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (s : ℝ) :
    Continuous (fun θ : ℝ => s * greenTang P Q s θ) := by
  have hps : Continuous (polarPt s) := continuous_polarPt_r s
  exact continuous_const.mul (((hP.continuous.comp hps).neg.mul Real.continuous_sin).add
    ((hQ.continuous.comp hps).mul Real.continuous_cos))

private lemma green_F_hasDerivAt {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q) (r : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), s * greenTang P Q s θ)
      (r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (dx Q (polarPt r θ) - dy P (polarPt r θ))) r := by
  have hdtang_cont := greenDTang_continuous hP hQ
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := r - 1) (b := r + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn hdtang_cont.continuousOn
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s θ => s * greenTang P Q s θ) (F' := greenDTang P Q)
    (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    (x₀ := r) (s := Metric.ball r 1) (Metric.ball_mem_nhds r one_pos)
    (bound := fun _ => max B 0)
    (Eventually.of_forall fun s => (greenTang_continuous_r hP hQ s).aestronglyMeasurable)
    ((greenTang_continuous_r hP hQ r).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((greenDTang_continuous_r hP hQ r).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ s hs => by
      have hs' : s ∈ Icc (r - 1) (r + 1) := by
        have := Metric.mem_ball.mp hs; rw [Real.dist_eq] at this
        rcases abs_le.mp this.le with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      exact (hB (s, θ) ⟨hs', Ioc_subset_Icc_self hθ⟩).trans (le_max_left _ _))
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ s _ => green_tang_dr hP hQ s θ)
  have hF_eq : (fun s : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), s * greenTang P Q s θ) =
      fun s => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), s * greenTang P Q s θ :=
    funext fun s => intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  rw [hF_eq]
  have hval : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), greenDTang P Q r θ) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (dx Q (polarPt r θ) - dy P (polarPt r θ)) := by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hdiff : ∀ θ : ℝ, greenDTang P Q r θ - greenDRad P Q r θ = r * (dx Q (polarPt r θ) - dy P (polarPt r θ)) := fun θ => by
      dsimp only [greenDTang, greenTang, greenDRad]
      linear_combination r * (dx Q (polarPt r θ) - dy P (polarPt r θ)) * Real.sin_sq_add_cos_sq θ
    have hi1 : IntervalIntegrable (greenDTang P Q r) volume 0 (2 * Real.pi) :=
      (greenDTang_continuous_r hP hQ r).intervalIntegrable _ _
    have hpr : Continuous (polarPt r) := continuous_polarPt_r r
    have hi_rhs : IntervalIntegrable (fun θ => r * (dx Q (polarPt r θ) - dy P (polarPt r θ))) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (((continuous_dx2 hQ).comp hpr).sub ((continuous_dy2 hP).comp hpr))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (greenDRad P Q r) volume 0 (2 * Real.pi) := by
      have heq : greenDRad P Q r = fun θ => greenDTang P Q r θ - r * (dx Q (polarPt r θ) - dy P (polarPt r θ)) :=
        funext fun θ => by linarith [hdiff θ]
      rw [heq]; exact hi1.sub hi_rhs
    calc (∫ θ in (0 : ℝ)..(2 * Real.pi), greenDTang P Q r θ)
        = (∫ θ in (0 : ℝ)..(2 * Real.pi), greenDTang P Q r θ) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), greenDRad P Q r θ) := by rw [green_rad_ftc hP hQ r, sub_zero]
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (greenDTang P Q r θ - greenDRad P Q r θ) :=
          (intervalIntegral.integral_sub hi1 hi2).symm
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), r * (dx Q (polarPt r θ) - dy P (polarPt r θ)) :=
          intervalIntegral.integral_congr fun θ _ => hdiff θ
      _ = r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (dx Q (polarPt r θ) - dy P (polarPt r θ)) :=
          intervalIntegral.integral_const_mul _ _
  exact hhd.2.congr_deriv hval

theorem green_disc_polar {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q)
    {R : ℝ} (_hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (dx Q ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
       dy P ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      R * (-P ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.sin θ +
           Q ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.cos θ) := by
  have hg_cont : Continuous (fun r : ℝ => r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (dx Q (polarPt r θ) - dy P (polarPt r θ))) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_dx2 hQ).comp continuous_polarPt).sub ((continuous_dy2 hP).comp continuous_polarPt)) _ _)
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := R)
    (f := fun s : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), s * greenTang P Q s θ)
    (fun r _ => green_F_hasDerivAt hP hQ r) (hg_cont.intervalIntegrable (0 : ℝ) R)
  simp only [zero_mul, intervalIntegral.integral_zero, sub_zero] at hres
  exact hres

theorem green_disc_center {P Q : ℂ → ℝ} (hP : ContDiff ℝ 2 P) (hQ : ContDiff ℝ 2 Q)
    (x : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in Metric.ball x R, (dx Q z - dy P z)) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      R * (-P (x + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.sin θ +
           Q (x + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Real.cos θ) := by
  have hcont : Continuous (fun z : ℂ => dx Q z - dy P z) := (continuous_dx2 hQ).sub (continuous_dy2 hP)
  rw [ball_integral_polar hR hcont.continuousOn]
  have hPs : ContDiff ℝ 2 (fun w => P (x + w)) := hP.comp (contDiff_const.add contDiff_id)
  have hQs : ContDiff ℝ 2 (fun w => Q (x + w)) := hQ.comp (contDiff_const.add contDiff_id)
  have hg := green_disc_polar hPs hQs hR
  rw [← hg]
  refine intervalIntegral.integral_congr fun r _ => ?_
  congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
  have hdx : dx (fun w => Q (x + w)) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      dx Q (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    unfold dx; congr 1; funext t; ring_nf
  have hdy : dy (fun w => P (x + w)) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      dy P (x + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    unfold dy; congr 1; funext t; ring_nf
  rw [hdx, hdy]

/-! ### Exact smooth curl identity and `1/2 ≤ beta s` -/

lemma curl_smooth_U {U : Field} (hok : okS U) (z : ℂ) :
    let jx : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covX U w).im
    let jy : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covY U w).im
    dx (fun w => U.2.2 w + jy w) z - dy (fun w => U.2.1 w + jx w) z =
      magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im := by
  intro jx jy
  have hψ_d : Differentiable ℝ U.1 := hok.1.differentiable smTop_ne_zero
  have hAx_d : Differentiable ℝ U.2.1 := hok.2.1.differentiable smTop_ne_zero
  have hAy_d : Differentiable ℝ U.2.2 := hok.2.2.differentiable smTop_ne_zero
  have hψx_eq : ∀ w, deriv (fun t : ℝ => U.1 (w + (t : ℂ))) 0 = fderiv ℝ U.1 w 1 :=
    deriv_x_eq_fderiv hψ_d
  have hψy_eq : ∀ w, deriv (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) 0 = fderiv ℝ U.1 w Complex.I :=
    deriv_y_eq_fderiv hψ_d
  have hdf := ((hok.1.fderiv_right (m := 2) three_le_smTop).differentiable (by simp))
  have hdx_ψx : HasDerivAt (fun t : ℝ => fderiv ℝ U.1 (z + (t : ℂ)) Complex.I)
      (fderiv ℝ (fun w => fderiv ℝ U.1 w Complex.I) z 1) 0 := by
    have hL : Differentiable ℝ (fun w => fderiv ℝ U.1 w Complex.I) :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiable.comp hdf
    simpa using hasDerivAt_line hL z 1
  have hdy_ψx : HasDerivAt (fun t : ℝ => fderiv ℝ U.1 (z + Complex.I * (t : ℂ)) 1)
      (fderiv ℝ (fun w => fderiv ℝ U.1 w 1) z Complex.I) 0 := by
    have hL : Differentiable ℝ (fun w => fderiv ℝ U.1 w 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).differentiable.comp hdf
    exact hasDerivAt_line hL z Complex.I
  have hsymm : fderiv ℝ (fun w => fderiv ℝ U.1 w Complex.I) z 1 =
      fderiv ℝ (fun w => fderiv ℝ U.1 w 1) z Complex.I := by
    have h2 := ((hok.1.of_le two_le_smTop).contDiffAt (x := z)).isSymmSndFDerivAt (n := 2) (by simp)
    have ha : fderiv ℝ (fun w => fderiv ℝ U.1 w Complex.I) z 1 = fderiv ℝ (fderiv ℝ U.1) z 1 Complex.I := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℂ Complex.I).hasFDerivAt.comp z (hdf z).hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ Complex.I) ∘ (fderiv ℝ U.1)) z 1 = _
      rw [h1]; rfl
    have hb : fderiv ℝ (fun w => fderiv ℝ U.1 w 1) z Complex.I = fderiv ℝ (fderiv ℝ U.1) z Complex.I 1 := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp z (hdf z).hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)) ∘ (fderiv ℝ U.1)) z Complex.I = _
      rw [h1]; rfl
    rw [ha, hb]; exact h2.eq 1 Complex.I
  have hdjy : dx jy z = (starRingEnd ℂ (fderiv ℝ U.1 z 1) * covY U z +
      starRingEnd ℂ (U.1 z) * (fderiv ℝ (fun w => fderiv ℝ U.1 w Complex.I) z 1 -
        Complex.I * (dx U.2.2 z : ℂ) * U.1 z -
        Complex.I * (U.2.2 z : ℂ) * fderiv ℝ U.1 z 1)).im := by
    have hψ_x : HasDerivAt (fun t : ℝ => U.1 (z + (t : ℂ))) (fderiv ℝ U.1 z 1) 0 := by
      simpa using hasDerivAt_line hψ_d z 1
    have hc_x := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_x
    have hAy_x : HasDerivAt (fun t : ℝ => (U.2.2 (z + (t : ℂ)) : ℂ)) (dx U.2.2 z : ℂ) 0 := by
      rw [show dx U.2.2 z = fderiv ℝ U.2.2 z 1 from deriv_x_eq_fderiv hAy_d z]
      have h1 : HasDerivAt (fun t : ℝ => U.2.2 (z + (t : ℂ))) (fderiv ℝ U.2.2 z 1) 0 := by
        simpa only [one_mul] using hasDerivAt_line hAy_d z (1 : ℂ)
      exact h1.ofReal_comp
    have hcovY_x : HasDerivAt (fun t : ℝ => covY U (z + (t : ℂ)))
        (fderiv ℝ (fun w => fderiv ℝ U.1 w Complex.I) z 1 -
          Complex.I * (dx U.2.2 z : ℂ) * U.1 z -
          Complex.I * (U.2.2 z : ℂ) * fderiv ℝ U.1 z 1) 0 := by
      have heq : (fun t : ℝ => covY U (z + (t : ℂ))) =
          fun t : ℝ => fderiv ℝ U.1 (z + (t : ℂ)) Complex.I -
            Complex.I * (U.2.2 (z + (t : ℂ)) : ℂ) * U.1 (z + (t : ℂ)) :=
        funext fun t => by unfold covY; rw [hψy_eq]
      rw [heq]; exact (hdx_ψx.sub ((hAy_x.const_mul Complex.I).mul hψ_x)).congr_deriv (by simp; ring)
    exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc_x.mul hcovY_x)).congr_deriv (by simp)).deriv
  have hdjx : dy jx z = (starRingEnd ℂ (fderiv ℝ U.1 z Complex.I) * covX U z +
      starRingEnd ℂ (U.1 z) * (fderiv ℝ (fun w => fderiv ℝ U.1 w 1) z Complex.I -
        Complex.I * (dy U.2.1 z : ℂ) * U.1 z -
        Complex.I * (U.2.1 z : ℂ) * fderiv ℝ U.1 z Complex.I)).im := by
    have hψ_y := hasDerivAt_line hψ_d z Complex.I
    have hc_y := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hψ_y
    have hAx_y : HasDerivAt (fun t : ℝ => (U.2.1 (z + Complex.I * (t : ℂ)) : ℂ)) (dy U.2.1 z : ℂ) 0 := by
      rw [show dy U.2.1 z = fderiv ℝ U.2.1 z Complex.I from deriv_y_eq_fderiv hAx_d z]
      exact (hasDerivAt_line hAx_d z Complex.I).ofReal_comp
    have hcovX_y : HasDerivAt (fun t : ℝ => covX U (z + Complex.I * (t : ℂ)))
        (fderiv ℝ (fun w => fderiv ℝ U.1 w 1) z Complex.I -
          Complex.I * (dy U.2.1 z : ℂ) * U.1 z -
          Complex.I * (U.2.1 z : ℂ) * fderiv ℝ U.1 z Complex.I) 0 := by
      have heq : (fun t : ℝ => covX U (z + Complex.I * (t : ℂ))) =
          fun t : ℝ => fderiv ℝ U.1 (z + Complex.I * (t : ℂ)) 1 -
            Complex.I * (U.2.1 (z + Complex.I * (t : ℂ)) : ℂ) * U.1 (z + Complex.I * (t : ℂ)) :=
        funext fun t => by unfold covX; rw [hψx_eq]
      rw [heq]; exact (hdy_ψx.sub ((hAx_y.const_mul Complex.I).mul hψ_y)).congr_deriv (by simp; ring)
    exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc_y.mul hcovX_y)).congr_deriv (by simp)).deriv
  have hjy_d : Differentiable ℝ jy :=
    Complex.imCLM.differentiable.comp ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp hψ_d).mul
      (by have heq : covY U = fun w => fderiv ℝ U.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * U.1 w :=
            funext fun w => by unfold covY; rw [hψy_eq]
          rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).differentiable.comp hdf).sub
            ((Complex.ofRealCLM.differentiable.comp hAy_d |>.const_mul Complex.I).mul hψ_d)))
  have hjx_d : Differentiable ℝ jx :=
    Complex.imCLM.differentiable.comp ((Complex.conjCLE.toContinuousLinearMap.differentiable.comp hψ_d).mul
      (by have heq : covX U = fun w => fderiv ℝ U.1 w 1 - Complex.I * (U.2.1 w : ℂ) * U.1 w :=
            funext fun w => by unfold covX; rw [hψx_eq]
          rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).differentiable.comp hdf).sub
            ((Complex.ofRealCLM.differentiable.comp hAx_d |>.const_mul Complex.I).mul hψ_d)))
  have hadd_dx : dx (fun w => U.2.2 w + jy w) z = dx U.2.2 z + dx jy z := by
    unfold dx
    have h1 : HasDerivAt (fun t : ℝ => U.2.2 (z + (t : ℂ))) (fderiv ℝ U.2.2 z 1) 0 := by
      simpa using hasDerivAt_line hAy_d z 1
    have h2 : HasDerivAt (fun t : ℝ => jy (z + (t : ℂ))) (fderiv ℝ jy z 1) 0 := by
      simpa using hasDerivAt_line hjy_d z 1
    exact (h1.add h2).deriv.trans (by rw [deriv_x_eq_fderiv hAy_d z, deriv_x_eq_fderiv hjy_d z])
  have hadd_dy : dy (fun w => U.2.1 w + jx w) z = dy U.2.1 z + dy jx z := by
    unfold dy
    exact ((hasDerivAt_line hAx_d z Complex.I).add (hasDerivAt_line hjx_d z Complex.I)).deriv.trans
      (by rw [deriv_y_eq_fderiv hAx_d z, deriv_y_eq_fderiv hjx_d z])
  rw [hadd_dx, hadd_dy, hdjy, hdjx, hsymm]
  have hcx_val : covX U z = fderiv ℝ U.1 z 1 - Complex.I * (U.2.1 z : ℂ) * U.1 z := by
    unfold covX; rw [hψx_eq]
  have hcy_val : covY U z = fderiv ℝ U.1 z Complex.I - Complex.I * (U.2.2 z : ℂ) * U.1 z := by
    unfold covY; rw [hψy_eq]
  rw [hcx_val, hcy_val]; unfold magB
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma bogomolny_pointwise {s : ℝ} (hs : 1 ≤ s) (U : Field) (z : ℂ) :
    (magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) / 2 ≤
    dens s U z := by
  have h1 : 0 ≤ ‖covX U z + Complex.I * covY U z‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (magB U z - (1 - ‖U.1 z‖ ^ 2) / 2) ^ 2 := sq_nonneg _
  have h3 : (1 - ‖U.1 z‖ ^ 2) ^ 2 ≤ s * (1 - ‖U.1 z‖ ^ 2) ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hs
  have hexp : ‖covX U z + Complex.I * covY U z‖ ^ 2 =
      ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 - 2 * (starRingEnd ℂ (covX U z) * covY U z).im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  unfold dens; linarith

lemma core_flux_eq_en_bound {s : ℝ} (hs : 1 ≤ s) {U : Field} (hok : okS U) (hc : core U) :
    ∃ R : ℝ, 0 < R ∧ (∀ z : ℂ, R ≤ ‖z‖ → ‖U.1 z‖ = 1 ∧ covX U z = 0 ∧ covY U z = 0 ∧ magB U z = 0) ∧
    (1 / 2 : ℝ) * (∫ z in Metric.ball (0 : ℂ) (R + 1), magB U z) ≤ en s U := by
  obtain ⟨R₀, hR₀, hcore⟩ := hc
  let R : ℝ := R₀ + 1
  have hR : 0 < R := by linarith
  refine ⟨R₀, hR₀, hcore, ?_⟩
  let jx : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covX U w).im
  let jy : ℂ → ℝ := fun w => (starRingEnd ℂ (U.1 w) * covY U w).im
  have hj_cd : ContDiff ℝ 2 jx ∧ ContDiff ℝ 2 jy := by
    have hcx : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (covX U) := by
      have heq : covX U = fun w => fderiv ℝ U.1 w 1 - Complex.I * (U.2.1 w : ℂ) * U.1 w :=
        funext fun w => by unfold covX; rw [deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hok.1.fderiv_right smTop_add_one_le)).sub
        ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp hok.2.1)).mul hok.1)
    have hcy : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (covY U) := by
      have heq : covY U = fun w => fderiv ℝ U.1 w Complex.I - Complex.I * (U.2.2 w : ℂ) * U.1 w :=
        funext fun w => by unfold covY; rw [deriv_y_eq_fderiv (hok.1.differentiable smTop_ne_zero)]
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp (hok.1.fderiv_right smTop_add_one_le)).sub
        ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp hok.2.2)).mul hok.1)
    exact ⟨((Complex.imCLM.contDiff.of_le le_top).comp
        (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hok.1).mul hcx)).of_le two_le_smTop,
      ((Complex.imCLM.contDiff.of_le le_top).comp
        (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hok.1).mul hcy)).of_le two_le_smTop⟩
  have hflux_eq : ∫ z in Metric.ball (0 : ℂ) R,
      (magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) =
      ∫ z in Metric.ball (0 : ℂ) R, magB U z := by
    have hP1 : ContDiff ℝ 2 (fun w => U.2.1 w + jx w) := (hok.2.1.of_le two_le_smTop).add hj_cd.1
    have hQ1 : ContDiff ℝ 2 (fun w => U.2.2 w + jy w) := (hok.2.2.of_le two_le_smTop).add hj_cd.2
    have h1 := green_disc_center hP1 hQ1 0 hR.le
    have h2 := green_disc_center (hok.2.1.of_le two_le_smTop) (hok.2.2.of_le two_le_smTop) 0 hR.le
    have hcurl_eq : ∀ z : ℂ, dx (fun w => U.2.2 w + jy w) z - dy (fun w => U.2.1 w + jx w) z =
        magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im :=
      curl_smooth_U hok
    simp_rw [hcurl_eq] at h1
    rw [h1]
    change _ = ∫ z in Metric.ball (0 : ℂ) R, (dx U.2.2 z - dy U.2.1 z)
    rw [h2]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hnm : ‖(0 : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = R := by
      simp [Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm Complex.I]
    obtain ⟨_, hx0, hy0, _⟩ := hcore _ (by linarith [hnm] : R₀ ≤ _)
    dsimp only [jx, jy]
    rw [hx0, hy0]
    simp
  have hd_zero : ∀ z : ℂ, R₀ ≤ ‖z‖ → dens s U z = 0 := fun z hz => by
    obtain ⟨hn1, hx0, hy0, hB0⟩ := hcore z hz
    unfold dens; rw [hn1, hx0, hy0, hB0]; simp
  have hint : Integrable (dens s U) := by
    have heq : dens s U = (Metric.ball (0 : ℂ) R).indicator (dens s U) := by
      funext z; by_cases hz : z ∈ Metric.ball (0 : ℂ) R
      · exact (Set.indicator_of_mem hz _).symm
      · rw [Set.indicator_of_notMem hz]; exact hd_zero z (by
          have : R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hz
          linarith)
    rw [heq]
    exact (((dens_cont hok).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hcont_lhs : Continuous (fun z : ℂ =>
      (magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) / 2) := by
    have heq : (fun z : ℂ => (magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) / 2) =
        fun z => (dx (fun w => U.2.2 w + jy w) z - dy (fun w => U.2.1 w + jx w) z) / 2 :=
      funext fun z => by rw [curl_smooth_U hok z]
    rw [heq]
    exact ((continuous_dx2 ((hok.2.2.of_le two_le_smTop).add hj_cd.2)).sub
      (continuous_dy2 ((hok.2.1.of_le two_le_smTop).add hj_cd.1))).div_const 2
  rw [← hflux_eq]
  calc (1 / 2 : ℝ) * ∫ z in Metric.ball (0 : ℂ) R,
          (magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im)
      = ∫ z in Metric.ball (0 : ℂ) R,
          (magB U z * (1 - ‖U.1 z‖ ^ 2) + 2 * (starRingEnd ℂ (covX U z) * covY U z).im) / 2 := by
        rw [← integral_const_mul]; congr 1; funext z; ring
    _ ≤ ∫ z in Metric.ball (0 : ℂ) R, dens s U z :=
        setIntegral_mono_on
          ((hcont_lhs.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall)
          hint.integrableOn measurableSet_ball fun z _ => bogomolny_pointwise hs U z
    _ ≤ en s U := setIntegral_le_integral hint (Eventually.of_forall (dens_nonneg (by linarith) U))

end GeoSlowDecay
