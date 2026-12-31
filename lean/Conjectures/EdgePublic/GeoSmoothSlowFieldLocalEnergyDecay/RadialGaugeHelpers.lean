import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.LocalFill

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

/-! ### Radial gauge primitive and `local_energy_quadratic_bound` -/

/-- Radial gauge primitive `φ(w) = -∫_0^1 (w - y) · A(y + t (w - y)) dt`. -/
def radialGaugePhi (y : ℂ) (Ax Ay : ℂ → ℝ) (w : ℂ) : ℝ :=
  -∫ t in (0 : ℝ)..1,
    ((w - y).re * Ax (y + (t : ℂ) * (w - y)) + (w - y).im * Ay (y + (t : ℂ) * (w - y)))

private lemma fderiv_apply_complex {f : ℂ → ℝ} (hf : Differentiable ℝ f) (p d : ℂ) :
    fderiv ℝ f p d = d.re * dx f p + d.im * dy f p := by
  have hd_eq : d = d.re • (1 : ℂ) + d.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hd_eq]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← deriv_x_eq_fderiv hf p, ← deriv_y_eq_fderiv hf p]
  rfl

/-- Pointwise Fréchet derivative of the radial gauge integrand `(w - y) · A(y + t (w - y))`. -/
private lemma radialGauge_integrand_fderiv {y : ℂ} {Ax Ay : ℂ → ℝ}
    (hAx_d : Differentiable ℝ Ax) (hAy_d : Differentiable ℝ Ay)
    (t : ℝ) (z : ℂ) :
    HasFDerivAt
      (fun v : ℂ => (v - y).re * Ax (y + (t : ℂ) * (v - y)) + (v - y).im * Ay (y + (t : ℂ) * (v - y)))
      ((Ax (y + (t : ℂ) * (z - y)) + t * (z - y).re * dx Ax (y + (t : ℂ) * (z - y)) +
          t * (z - y).im * dx Ay (y + (t : ℂ) * (z - y))) • Complex.reCLM +
       (Ay (y + (t : ℂ) * (z - y)) + t * (z - y).re * dy Ax (y + (t : ℂ) * (z - y)) +
          t * (z - y).im * dy Ay (y + (t : ℂ) * (z - y))) • Complex.imCLM) z := by
  let pt : ℂ → ℂ := fun v => y + (t : ℂ) * (v - y)
  have hpt_fd : HasFDerivAt pt (t • ContinuousLinearMap.id ℝ ℂ) z := by
    have h1 : HasFDerivAt (fun v : ℂ => v - y) (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).sub_const y
    refine (h1.const_smul t |>.const_add y).congr_of_eventuallyEq
      (Eventually.of_forall fun v => by simp [pt, Complex.real_smul])
  have hAx_fd : HasFDerivAt (fun v : ℂ => Ax (pt v))
      ((fderiv ℝ Ax (pt z)).comp (t • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hAx_d (pt z)).hasFDerivAt.comp z hpt_fd
  have hAy_fd : HasFDerivAt (fun v : ℂ => Ay (pt v))
      ((fderiv ℝ Ay (pt z)).comp (t • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hAy_d (pt z)).hasFDerivAt.comp z hpt_fd
  have hre_fd : HasFDerivAt (fun v : ℂ => (v - y).re) Complex.reCLM z :=
    (Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).congr_fderiv
      (ContinuousLinearMap.ext fun d => by simp)
  have him_fd : HasFDerivAt (fun v : ℂ => (v - y).im) Complex.imCLM z :=
    (Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).congr_fderiv
      (ContinuousLinearMap.ext fun d => by simp)
  have h1 := hre_fd.mul hAx_fd
  have h2 := him_fd.mul hAy_fd
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun d => ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, map_smul, pt]
  rw [fderiv_apply_complex hAx_d, fderiv_apply_complex hAy_d]; ring

lemma radialGaugePhi_grad {y : ℂ} {Ax Ay : ℂ → ℝ}
    (hAx : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) Ax)
    (hAy : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) Ay) :
    ContDiff ℝ 1 (radialGaugePhi y Ax Ay) ∧
    ∀ w : ℂ,
      Ax w + fderiv ℝ (radialGaugePhi y Ax Ay) w 1 =
        -(w - y).im * ∫ t in (0 : ℝ)..1, t * (dx Ay (y + (t : ℂ) * (w - y)) - dy Ax (y + (t : ℂ) * (w - y))) ∧
      Ay w + fderiv ℝ (radialGaugePhi y Ax Ay) w Complex.I =
        (w - y).re * ∫ t in (0 : ℝ)..1, t * (dx Ay (y + (t : ℂ) * (w - y)) - dy Ax (y + (t : ℂ) * (w - y))) := by
  have hAx_d := hAx.differentiable smTop_ne_zero
  have hAy_d := hAy.differentiable smTop_ne_zero
  have hdxAx_eq : ∀ z, dx Ax z = fderiv ℝ Ax z 1 := deriv_x_eq_fderiv hAx_d
  have hdyAx_eq : ∀ z, dy Ax z = fderiv ℝ Ax z Complex.I := deriv_y_eq_fderiv hAx_d
  have hdxAy_eq : ∀ z, dx Ay z = fderiv ℝ Ay z 1 := deriv_x_eq_fderiv hAy_d
  have hdyAy_eq : ∀ z, dy Ay z = fderiv ℝ Ay z Complex.I := deriv_y_eq_fderiv hAy_d
  have hdxAx_c : Continuous (dx Ax) := by
    rw [funext hdxAx_eq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hAx.continuous_fderiv smTop_ne_zero)
  have hdyAx_c : Continuous (dy Ax) := by
    rw [funext hdyAx_eq]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hAx.continuous_fderiv smTop_ne_zero)
  have hdxAy_c : Continuous (dx Ay) := by
    rw [funext hdxAy_eq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hAy.continuous_fderiv smTop_ne_zero)
  have hdyAy_c : Continuous (dy Ay) := by
    rw [funext hdyAy_eq]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hAy.continuous_fderiv smTop_ne_zero)
  let F : ℂ → ℝ → ℝ := fun w t =>
    (w - y).re * Ax (y + (t : ℂ) * (w - y)) + (w - y).im * Ay (y + (t : ℂ) * (w - y))
  let Gx : ℂ → ℝ → ℝ := fun w t =>
    Ax (y + (t : ℂ) * (w - y)) + t * (w - y).re * dx Ax (y + (t : ℂ) * (w - y)) + t * (w - y).im * dx Ay (y + (t : ℂ) * (w - y))
  let Gy : ℂ → ℝ → ℝ := fun w t =>
    Ay (y + (t : ℂ) * (w - y)) + t * (w - y).re * dy Ax (y + (t : ℂ) * (w - y)) + t * (w - y).im * dy Ay (y + (t : ℂ) * (w - y))
  have hGx_c : Continuous (fun p : ℂ × ℝ => Gx p.1 p.2) := by
    have hpt : Continuous (fun p : ℂ × ℝ => y + (p.2 : ℂ) * (p.1 - y)) :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_fst.sub continuous_const))
    exact ((hAx.continuous.comp hpt).add ((continuous_snd.mul (Complex.continuous_re.comp (continuous_fst.sub continuous_const))).mul (hdxAx_c.comp hpt))).add
      ((continuous_snd.mul (Complex.continuous_im.comp (continuous_fst.sub continuous_const))).mul (hdxAy_c.comp hpt))
  have hGy_c : Continuous (fun p : ℂ × ℝ => Gy p.1 p.2) := by
    have hpt : Continuous (fun p : ℂ × ℝ => y + (p.2 : ℂ) * (p.1 - y)) :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_fst.sub continuous_const))
    exact ((hAy.continuous.comp hpt).add ((continuous_snd.mul (Complex.continuous_re.comp (continuous_fst.sub continuous_const))).mul (hdyAx_c.comp hpt))).add
      ((continuous_snd.mul (Complex.continuous_im.comp (continuous_fst.sub continuous_const))).mul (hdyAy_c.comp hpt))
  -- Exact Fréchet derivative of `F (·) t` at `w`!
  have hF_fd : ∀ w : ℂ,
      HasFDerivAt (radialGaugePhi y Ax Ay)
        (-( (∫ t in (0 : ℝ)..1, Gx w t) • Complex.reCLM + (∫ t in (0 : ℝ)..1, Gy w t) • Complex.imCLM)) w := by
    intro w
    let L : ℂ → ℝ → (ℂ →L[ℝ] ℝ) := fun z t => (Gx z t) • Complex.reCLM + (Gy z t) • Complex.imCLM
    have hL_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall w 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖L z t‖ ≤ M := by
      obtain ⟨M1, hM1⟩ := ((isCompact_closedBall w 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hGx_c.continuousOn
      obtain ⟨M2, hM2⟩ := ((isCompact_closedBall w 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hGy_c.continuousOn
      refine ⟨max M1 0 + max M2 0, by positivity, fun z hz t ht => ?_⟩
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have hre_n : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by simpa using Complex.abs_re_le_norm c
      have him_n : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by simpa using Complex.abs_im_le_norm c
      nlinarith only [(hM1 (z, t) ⟨hz, ht⟩).trans (le_max_left M1 0), (hM2 (z, t) ⟨hz, ht⟩).trans (le_max_left M2 0),
        norm_nonneg (Gx z t), norm_nonneg (Gy z t), hre_n, him_n, norm_nonneg Complex.reCLM, norm_nonneg Complex.imCLM]
    obtain ⟨M, hM_nn, hM_bd⟩ := hL_bound
    have hhd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := L) (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (x₀ := w) (s := Metric.ball w 1) (Metric.ball_mem_nhds w one_pos)
      (bound := fun _ => M)
      (Eventually.of_forall fun z => (by
        have hpt : Continuous (fun t : ℝ => y + (t : ℂ) * (z - y)) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact ((continuous_const.mul (hAx.continuous.comp hpt)).add (continuous_const.mul (hAy.continuous.comp hpt))).aestronglyMeasurable))
      (by
        have hpt : Continuous (fun t : ℝ => y + (t : ℂ) * (w - y)) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact ((continuous_const.mul (hAx.continuous.comp hpt)).add (continuous_const.mul (hAy.continuous.comp hpt))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hGx_c.comp (continuous_const.prodMk continuous_id) |>.smul continuous_const).add
        (hGy_c.comp (continuous_const.prodMk continuous_id) |>.smul continuous_const) |>.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht z hz =>
        hM_bd z (Metric.ball_subset_closedBall hz) t (Ioc_subset_Icc_self ht))
      (integrableOn_const (C := M) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ z _ =>
        radialGauge_integrand_fderiv hAx_d hAy_d t z)
    have hphi_eq : radialGaugePhi y Ax Ay = fun z => -(∫ t in Ioc (0 : ℝ) 1, F z t) :=
      funext fun z => by unfold radialGaugePhi; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hphi_eq]
    have hres := hhd.neg
    refine hres.congr_fderiv ?_
    have hi_Gx : IntegrableOn (Gx w) (Ioc (0 : ℝ) 1) :=
      (hGx_c.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi_Gy : IntegrableOn (Gy w) (Ioc (0 : ℝ) 1) :=
      (hGy_c.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi_L : (∫ t in Ioc (0 : ℝ) 1, L w t) =
        (∫ t in (0 : ℝ)..1, Gx w t) • Complex.reCLM + (∫ t in (0 : ℝ)..1, Gy w t) • Complex.imCLM := by
      have h1 : (∫ t in Ioc (0 : ℝ) 1, L w t) = (∫ t in Ioc (0 : ℝ) 1, Gx w t • Complex.reCLM) +
          (∫ t in Ioc (0 : ℝ) 1, Gy w t • Complex.imCLM) :=
        integral_add (hi_Gx.smul_const Complex.reCLM) (hi_Gy.smul_const Complex.imCLM)
      rw [h1, integral_smul_const, integral_smul_const, ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one]
    rw [hi_L]
  have hphi_cd : ContDiff ℝ 1 (radialGaugePhi y Ax Ay) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w => (hF_fd w).differentiableAt, ?_⟩
    have heq : fderiv ℝ (radialGaugePhi y Ax Ay) = fun w =>
        -((∫ t in (0 : ℝ)..1, Gx w t) • Complex.reCLM + (∫ t in (0 : ℝ)..1, Gy w t) • Complex.imCLM) :=
      funext fun w => (hF_fd w).fderiv
    rw [heq]
    have hcx : Continuous (fun w => ∫ t in (0 : ℝ)..1, Gx w t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGx_c 0 1
    have hcy : Continuous (fun w => ∫ t in (0 : ℝ)..1, Gy w t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGy_c 0 1
    exact ((hcx.smul continuous_const).add (hcy.smul continuous_const)).neg
  refine ⟨hphi_cd, fun w => ?_⟩
  have hftc_A : ∀ (A : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) A →
      Continuous (dx A) → Continuous (dy A) →
      A w = ∫ t in (0 : ℝ)..1,
        (A (y + (t : ℂ) * (w - y)) + t * (w - y).re * dx A (y + (t : ℂ) * (w - y)) +
          t * (w - y).im * dy A (y + (t : ℂ) * (w - y))) := fun A hA hdxA hdyA => by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s * A (y + (s : ℂ) * (w - y)))
          (A (y + (t : ℂ) * (w - y)) + t * (w - y).re * dx A (y + (t : ℂ) * (w - y)) +
            t * (w - y).im * dy A (y + (t : ℂ) * (w - y))) t := fun t _ => by
      have hl : HasDerivAt (fun s : ℝ => y + (s : ℂ) * (w - y)) (w - y) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (w - y)).const_add y
      have hA_t := (hA.differentiable smTop_ne_zero (y + (t : ℂ) * (w - y))).hasFDerivAt.comp_hasDerivAt t hl
      have hfd_val : fderiv ℝ A (y + (t : ℂ) * (w - y)) (w - y) =
          (w - y).re * dx A (y + (t : ℂ) * (w - y)) + (w - y).im * dy A (y + (t : ℂ) * (w - y)) :=
        fderiv_apply_complex (hA.differentiable smTop_ne_zero) (y + (t : ℂ) * (w - y)) (w - y)
      exact ((hasDerivAt_id t).mul hA_t).congr_deriv (by rw [hfd_val]; simp only [Function.comp_apply, id_eq]; ring)
    have hpt : Continuous (fun t : ℝ => y + (t : ℂ) * (w - y)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hc : Continuous (fun t : ℝ => A (y + (t : ℂ) * (w - y)) +
        t * (w - y).re * dx A (y + (t : ℂ) * (w - y)) + t * (w - y).im * dy A (y + (t : ℂ) * (w - y))) :=
      ((hA.continuous.comp hpt).add ((continuous_id.mul continuous_const).mul (hdxA.comp hpt))).add
        ((continuous_id.mul continuous_const).mul (hdyA.comp hpt))
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)).symm
  have hpt : Continuous (fun t : ℝ => y + (t : ℂ) * (w - y)) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  constructor
  · rw [(hF_fd w).fderiv]; simp only [neg_apply, add_apply,
      smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re,
      Complex.one_im, smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hftc_A Ax hAx hdxAx_c hdyAx_c, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub
        (f := fun t => Ax (y + (t : ℂ) * (w - y)) + t * (w - y).re * dx Ax (y + (t : ℂ) * (w - y)) +
          t * (w - y).im * dy Ax (y + (t : ℂ) * (w - y)))
        (g := fun t => Gx w t)
        ((((hAx.continuous.comp hpt).add ((continuous_id.mul continuous_const).mul (hdxAx_c.comp hpt))).add
          ((continuous_id.mul continuous_const).mul (hdyAx_c.comp hpt))).intervalIntegrable 0 1)
        ((hGx_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by dsimp [Gx]; ring
  · rw [(hF_fd w).fderiv]; simp only [neg_apply, add_apply,
      smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re,
      Complex.I_im, smul_eq_mul, mul_one, mul_zero, zero_add]
    rw [hftc_A Ay hAy hdxAy_c hdyAy_c, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub
        (f := fun t => Ay (y + (t : ℂ) * (w - y)) + t * (w - y).re * dx Ay (y + (t : ℂ) * (w - y)) +
          t * (w - y).im * dy Ay (y + (t : ℂ) * (w - y)))
        (g := fun t => Gy w t)
        ((((hAy.continuous.comp hpt).add ((continuous_id.mul continuous_const).mul (hdxAy_c.comp hpt))).add
          ((continuous_id.mul continuous_const).mul (hdyAy_c.comp hpt))).intervalIntegrable 0 1)
        ((hGy_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by dsimp [Gy]; ring

/-- Cauchy-Schwarz on `[0, 1]` with weight `t`: `(∫_0^1 t f(t))^2 ≤ (1/2) ∫_0^1 t f(t)^2`. -/
lemma weighted_cs_unit {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, t * f t) ^ 2 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, t * f t ^ 2 := by
  set I := ∫ t in (0 : ℝ)..1, t * f t
  set c := 2 * I
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, t * (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht => mul_nonneg ht.1 (sq_nonneg _)
  have heq : (fun t : ℝ => t * (f t - c) ^ 2) = fun t => t * f t ^ 2 - 2 * c * (t * f t) + c ^ 2 * t :=
    funext fun t => by ring
  rw [heq,
    intervalIntegral.integral_add
      (f := fun t => t * f t ^ 2 - 2 * c * (t * f t))
      (g := fun t => c ^ 2 * t)
      (((continuous_id.mul (hf.pow 2)).sub (continuous_const.mul (continuous_id.mul hf))).intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
    intervalIntegral.integral_sub
      (f := fun t => t * f t ^ 2)
      (g := fun t => 2 * c * (t * f t))
      ((continuous_id.mul (hf.pow 2)).intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_id.mul hf)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id] at hnn
  norm_num at hnn; dsimp [c, I] at hnn; linarith

/-- Key radial-gauge bound:
    `∫_0^{2π} (r * ∫_0^1 t B(y + t r e^{iθ}) dt - μ r / 2)^2 dθ ≤ (1/2) ∫_{B_r(y)} (B - μ)^2`! -/
lemma radialGauge_tang_l2_bound {B : ℂ → ℝ} (hB : Continuous B) (y : ℂ) {r : ℝ} (hr : 0 < r) (μ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r * (∫ t in (0 : ℝ)..1, t * B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - μ * r / 2) ^ 2) ≤
    (1 / 2 : ℝ) * ∫ z in Metric.ball y r, (B z - μ) ^ 2 := by
  have hpt : ∀ θ : ℝ,
      (r * (∫ t in (0 : ℝ)..1, t * B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - μ * r / 2) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..r, u * (B (y + (u : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - μ) ^ 2 := by
    intro θ
    let f : ℝ → ℝ := fun t => B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - μ
    have hf_c : Continuous f :=
      (hB.comp (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))).sub continuous_const
    have hdiff : r * (∫ t in (0 : ℝ)..1, t * B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - μ * r / 2 =
        r * ∫ t in (0 : ℝ)..1, t * f t := by
      have h1 : μ / 2 = ∫ t in (0 : ℝ)..1, t * μ := by rw [intervalIntegral.integral_mul_const, integral_id]; norm_num; ring
      have hc1 : Continuous (fun t : ℝ => t * B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
        continuous_id.mul (hB.comp (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)))
      calc _ = r * ((∫ t in (0 : ℝ)..1, t * B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - (∫ t in (0 : ℝ)..1, t * μ)) := by
              rw [← h1]; ring
        _ = r * ∫ t in (0 : ℝ)..1, t * f t := by
              rw [← intervalIntegral.integral_sub
                (f := fun t => t * B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
                (g := fun t => t * μ)
                (hc1.intervalIntegrable 0 1) ((continuous_id.mul continuous_const).intervalIntegrable 0 1)]
              congr 1; exact intervalIntegral.integral_congr fun t _ => by dsimp [f]; ring
    rw [hdiff, mul_pow]
    have hcs := weighted_cs_unit hf_c
    have hchg : r ^ 2 * (∫ t in (0 : ℝ)..1, t * f t ^ 2) =
        ∫ u in (0 : ℝ)..r, u * (B (y + (u : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - μ) ^ 2 := by
      have h2 := intervalIntegral.integral_comp_mul_right
        (fun u => u * (B (y + (u : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - μ) ^ 2) hr.ne' (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at h2
      rw [show r ^ 2 * (∫ t in (0 : ℝ)..1, t * f t ^ 2) =
          r * ∫ t in (0 : ℝ)..1, (t * r) * (B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - μ) ^ 2 by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by dsimp [f]; ring, h2]
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    nlinarith only [hcs, hchg, sq_nonneg r]
  have hRHS_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ u in (0 : ℝ)..r, u * (B (y + (u : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - μ) ^ 2) =
      ∫ z in Metric.ball y r, (B z - μ) ^ 2 := by
    rw [ball_integral_polar (f := fun z => (B z - μ) ^ 2) hr.le ((hB.sub continuous_const).pow 2).continuousOn]
    simp_rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)]
    have hcont_p : Continuous (fun p : ℝ × ℝ => p.1 * (B (y + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) - μ) ^ 2) :=
      continuous_fst.mul (((hB.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))))).sub continuous_const).pow 2)
    have hI : Integrable (fun p : ℝ × ℝ => p.1 * (B (y + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) - μ) ^ 2)
        ((volume.restrict (Ioc (0 : ℝ) r)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
      haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) r)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := r)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn hcont_p.continuousOn
      refine (integrable_const (max M 0)).mono' hcont_p.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p ⟨h1, h2⟩
      exact (hM p ⟨Ioc_subset_Icc_self h1, Ioc_subset_Icc_self h2⟩).trans (le_max_left _ _)
    calc _ = ∫ u in Ioc (0 : ℝ) r, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), u * (B (y + (u : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - μ) ^ 2 :=
            (integral_integral_swap hI).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioc fun u _ => integral_const_mul _ _
  have hLHS_c : Continuous (fun θ : ℝ =>
      (r * (∫ t in (0 : ℝ)..1, t * B (y + ((t * r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) - μ * r / 2) ^ 2) :=
    ((continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_snd.mul (hB.comp (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))))))) 0 1)).sub continuous_const).pow 2
  have hRHS_c : Continuous (fun θ : ℝ => ∫ u in (0 : ℝ)..r, u * (B (y + (u : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - μ) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_snd.mul (((hB.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))))).sub continuous_const).pow 2)) 0 r
  rw [← hRHS_eq, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hLHS_c.intervalIntegrable _ _) ((continuous_const.mul hRHS_c).intervalIntegrable _ _) fun θ _ => hpt θ

/-- Exact gauge-potential derivative of `windFactor y m w = ((w - y) / ‖w - y‖)^(-m)`:
    `Im(conj g * ∂_x g) = m * (w - y).im / ‖w - y‖^2` and
    `Im(conj g * ∂_y g) = -m * (w - y).re / ‖w - y‖^2`! -/
lemma windFactor_gauge_deriv (y : ℂ) (m : ℤ) {w : ℂ} (hw : w ≠ y) :
    (starRingEnd ℂ (windFactor y m w) * deriv (fun a : ℝ => windFactor y m (w + (a : ℂ))) 0).im =
      (m : ℝ) * (w - y).im / ‖w - y‖ ^ 2 ∧
    (starRingEnd ℂ (windFactor y m w) * deriv (fun a : ℝ => windFactor y m (w + Complex.I * (a : ℂ))) 0).im =
      -(m : ℝ) * (w - y).re / ‖w - y‖ ^ 2 := by
  let u : ℂ → ℂ := fun z => (z - y) / (‖z - y‖ : ℂ)
  have hne : ‖w - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
  have hu_ne : u w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hw) (Complex.ofReal_ne_zero.mpr hne)
  have hpos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hu_norm : ∀ z : ℂ, z ≠ y → ‖u z‖ = 1 := fun z hz => by
    dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))]
  -- Use `u_norm w = 1` directly!
  have hdir : ∀ (d : ℂ),
      (starRingEnd ℂ (windFactor y m w) * deriv (fun a : ℝ => windFactor y m (w + d * (a : ℂ))) 0).im =
      (m : ℝ) * ((w - y).im * d.re - (w - y).re * d.im) / ‖w - y‖ ^ 2 := fun d => by
    have hfd_w : HasDerivAt (fun a : ℝ => (w + d * (a : ℂ)) - y) d 0 := by
      have h1 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul d).const_add w).sub_const y
      exact h1.congr_deriv (by simp)
    have hns_d : HasDerivAt (fun a : ℝ => ‖(w + d * (a : ℂ)) - y‖)
        ((starRingEnd ℂ (w - y) * d).re / ‖w - y‖) 0 := by
      have heq : (fun a : ℝ => ‖(w + d * (a : ℂ)) - y‖) =
          fun a => Real.sqrt (((w - y).re + d.re * a) ^ 2 + ((w - y).im + d.im * a) ^ 2) := funext fun a => by
        rw [show w + d * (a : ℂ) - y = (w - y) + d * (a : ℂ) by ring,
          ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        congr 1; simp [Complex.mul_re, Complex.mul_im]; ring
      rw [heq]
      have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul d.re).const_add (w - y).re).pow 2
      have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul d.im).const_add (w - y).im).pow 2
      have hns : (w - y).re ^ 2 + (w - y).im ^ 2 = ‖w - y‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hpos_s : ((w - y).re + d.re * 0) ^ 2 + ((w - y).im + d.im * 0) ^ 2 ≠ 0 := by
        rw [mul_zero, add_zero, mul_zero, add_zero, hns]; positivity
      have hsq_rt : Real.sqrt (((fun x => (w - y).re + d.re * id x) ^ 2 + (fun x => (w - y).im + d.im * id x) ^ 2) 0) = ‖w - y‖ := by
        simp only [Pi.add_apply, Pi.pow_apply, id_eq, mul_zero, add_zero, hns, Real.sqrt_sq hpos.le]
      refine ((h1.add h2).sqrt hpos_s).congr_deriv ?_
      rw [hsq_rt]
      simp only [id_eq, mul_zero, add_zero, show (2 - 1 : ℕ) = 1 by rfl, pow_one, mul_one,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hu_d : HasDerivAt (fun a : ℝ => u (w + d * (a : ℂ)))
        ((d * (‖w - y‖ : ℂ) - (w - y) * (((starRingEnd ℂ (w - y) * d).re / ‖w - y‖ : ℝ) : ℂ)) / (‖w - y‖ : ℂ) ^ 2) 0 := by
      have hd := hfd_w.div hns_d.ofReal_comp (by simpa using Complex.ofReal_ne_zero.mpr hne)
      exact hd.congr_deriv (by simp)
    have hzd_base : HasDerivAt (fun z : ℂ => z ^ (-m)) ((-m : ℂ) * (u w) ^ (-m - 1)) (u w) := by
      simpa using hasDerivAt_zpow (-m) (u w) (Or.inl hu_ne)
    have hzd : HasDerivAt (fun a : ℝ => u (w + d * (a : ℂ)) ^ (-m))
        ((-m : ℂ) * (u w) ^ (-m - 1) * ((d * (‖w - y‖ : ℂ) - (w - y) * (((starRingEnd ℂ (w - y) * d).re / ‖w - y‖ : ℝ) : ℂ)) / (‖w - y‖ : ℂ) ^ 2)) 0 := by
      have h0 : u (w + d * ((0 : ℝ) : ℂ)) = u w := by simp
      have hbase : HasDerivAt (fun z : ℂ => z ^ (-m)) ((-m : ℂ) * (u w) ^ (-m - 1)) (u (w + d * ((0 : ℝ) : ℂ))) := by
        rwa [h0]
      exact (HasDerivAt.scomp (0 : ℝ) hbase hu_d).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have heq_f : (fun a : ℝ => windFactor y m (w + d * (a : ℂ))) = fun a : ℝ => u (w + d * (a : ℂ)) ^ (-m) := rfl
    rw [heq_f, hzd.deriv]
    have h1 : windFactor y m w = u w ^ (-m) := rfl
    rw [h1]
    have hu_conj : starRingEnd ℂ (u w ^ (-m)) * u w ^ (-m - 1) = starRingEnd ℂ (u w) := by
      have hu1 : u w * starRingEnd ℂ (u w) = 1 := by
        rw [Complex.mul_conj', hu_norm w hw, Complex.ofReal_one, one_pow]
      have hz1 : u w ^ (-m) * starRingEnd ℂ (u w ^ (-m)) = 1 := by
        rw [Complex.mul_conj', norm_zpow, hu_norm w hw, one_zpow, Complex.ofReal_one, one_pow]
      rw [zpow_sub_one₀ hu_ne, ← mul_assoc, mul_comm (starRingEnd ℂ (u w ^ (-m))), hz1, one_mul]
      exact inv_eq_of_mul_eq_one_right hu1
    rw [show starRingEnd ℂ (u w ^ (-m)) * ((-m : ℂ) * u w ^ (-m - 1) *
        ((d * (‖w - y‖ : ℂ) - (w - y) * (((starRingEnd ℂ (w - y) * d).re / ‖w - y‖ : ℝ) : ℂ)) / (‖w - y‖ : ℂ) ^ 2)) =
        (-m : ℂ) * (starRingEnd ℂ (u w ^ (-m)) * u w ^ (-m - 1)) *
        ((d * (‖w - y‖ : ℂ) - (w - y) * (((starRingEnd ℂ (w - y) * d).re / ‖w - y‖ : ℝ) : ℂ)) / (‖w - y‖ : ℂ) ^ 2) by ring, hu_conj]
    dsimp [u]
    rw [map_div₀, Complex.conj_ofReal]
    have hnc : (‖w - y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hval : (starRingEnd ℂ (w - y) / (‖w - y‖ : ℂ)) *
        ((d * (‖w - y‖ : ℂ) - (w - y) * (((starRingEnd ℂ (w - y) * d).re / ‖w - y‖ : ℝ) : ℂ)) / (‖w - y‖ : ℂ) ^ 2) =
        (starRingEnd ℂ (w - y) * d - (((starRingEnd ℂ (w - y) * d).re : ℝ) : ℂ)) / (‖w - y‖ : ℂ) ^ 2 := by
      have hsq : starRingEnd ℂ (w - y) * (w - y) = (‖w - y‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj']
      rw [Complex.ofReal_div]
      field_simp [hnc]
      linear_combination -(((starRingEnd ℂ (w - y) * d).re : ℝ) : ℂ) * hsq
    rw [show (-m : ℂ) * (starRingEnd ℂ (w - y) / (‖w - y‖ : ℂ)) *
        ((d * (‖w - y‖ : ℂ) - (w - y) * (((starRingEnd ℂ (w - y) * d).re / ‖w - y‖ : ℝ) : ℂ)) / (‖w - y‖ : ℂ) ^ 2) =
        (-m : ℂ) * ((starRingEnd ℂ (w - y) / (‖w - y‖ : ℂ)) *
        ((d * (‖w - y‖ : ℂ) - (w - y) * (((starRingEnd ℂ (w - y) * d).re / ‖w - y‖ : ℝ) : ℂ)) / (‖w - y‖ : ℂ) ^ 2)) by ring,
      hval, ← Complex.ofReal_pow, ← mul_div_assoc, Complex.div_ofReal_im, mul_div_assoc]
    have hm_im : ((-m : ℂ) * (starRingEnd ℂ (w - y) * d - (((starRingEnd ℂ (w - y) * d).re : ℝ) : ℂ))).im =
        (m : ℝ) * ((w - y).im * d.re - (w - y).re * d.im) := by
      simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hm_im, mul_div_assoc]; simp only [Complex.sub_im, Complex.sub_re]
  exact ⟨by simpa only [one_mul, Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero] using hdir 1,
         by simpa only [Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, mul_neg, neg_mul] using hdir Complex.I⟩

/-- Product gauge-potential rule: `Im(conj (g₁ g₂) * ∂(g₁ g₂)) = Im(conj g₁ * ∂ g₁) + Im(conj g₂ * ∂ g₂)`
    for unit-modulus `g₁, g₂`! -/
lemma unit_mul_gauge_deriv {g₁ g₂ : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hg₁ : DifferentiableOn ℝ g₁ S) (hg₂ : DifferentiableOn ℝ g₂ S)
    (hu₁ : ∀ w ∈ S, ‖g₁ w‖ = 1) (hu₂ : ∀ w ∈ S, ‖g₂ w‖ = 1)
    {w : ℂ} (hw : w ∈ S) (d : ℂ) :
    (starRingEnd ℂ (g₁ w * g₂ w) * deriv (fun a : ℝ => g₁ (w + d * (a : ℂ)) * g₂ (w + d * (a : ℂ))) 0).im =
    (starRingEnd ℂ (g₁ w) * deriv (fun a : ℝ => g₁ (w + d * (a : ℂ))) 0).im +
    (starRingEnd ℂ (g₂ w) * deriv (fun a : ℝ => g₂ (w + d * (a : ℂ))) 0).im := by
  have hd₁ := hasDerivAt_on_open_line hS hg₁ hw d
  have hd₂ := hasDerivAt_on_open_line hS hg₂ hw d
  rw [show (fun a : ℝ => g₁ (w + d * (a : ℂ)) * g₂ (w + d * (a : ℂ))) =
    (fun a : ℝ => g₁ (w + d * (a : ℂ))) * (fun a : ℝ => g₂ (w + d * (a : ℂ))) from rfl,
    (hd₁.mul hd₂).deriv, hd₁.deriv, hd₂.deriv]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, map_mul]
  have h1 : starRingEnd ℂ (g₁ w) * g₁ w = 1 := by rw [mul_comm, Complex.mul_conj', hu₁ w hw]; simp
  have h2 : starRingEnd ℂ (g₂ w) * g₂ w = 1 := by rw [mul_comm, Complex.mul_conj', hu₂ w hw]; simp
  have hre : starRingEnd ℂ (g₁ w) * starRingEnd ℂ (g₂ w) * (fderiv ℝ g₁ w d * g₂ w + g₁ w * fderiv ℝ g₂ w d) =
      starRingEnd ℂ (g₁ w) * fderiv ℝ g₁ w d + starRingEnd ℂ (g₂ w) * fderiv ℝ g₂ w d := by
    calc _ = (starRingEnd ℂ (g₂ w) * g₂ w) * (starRingEnd ℂ (g₁ w) * fderiv ℝ g₁ w d) +
             (starRingEnd ℂ (g₁ w) * g₁ w) * (starRingEnd ℂ (g₂ w) * fderiv ℝ g₂ w d) := by ring
      _ = _ := by rw [h1, h2, one_mul, one_mul]
  rw [hre, Complex.add_im]

/-- Gauge-potential derivative of `exp(I * p w)`: `Im(conj(exp(I p)) * ∂_d(exp(I p))) = fderiv ℝ p w d`! -/
lemma exp_I_gauge_deriv {p : ℂ → ℝ} (hp : Differentiable ℝ p) (w d : ℂ) :
    (starRingEnd ℂ (Complex.exp (Complex.I * (p w : ℂ))) *
      deriv (fun a : ℝ => Complex.exp (Complex.I * (p (w + d * (a : ℂ)) : ℂ))) 0).im =
    fderiv ℝ p w d := by
  have hd : HasDerivAt (fun a : ℝ => p (w + d * (a : ℂ))) (fderiv ℝ p w d) 0 := hasDerivAt_line hp w d
  have he : HasDerivAt (fun a : ℝ => Complex.exp (Complex.I * (p (w + d * (a : ℂ)) : ℂ)))
      (Complex.exp (Complex.I * (p w : ℂ)) * (Complex.I * (fderiv ℝ p w d : ℂ))) 0 :=
    (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hd.ofReal_comp.const_mul Complex.I).cexp)
  rw [he.deriv]
  have hunit : starRingEnd ℂ (Complex.exp (Complex.I * (p w : ℂ))) * Complex.exp (Complex.I * (p w : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj', mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp
  rw [← mul_assoc, hunit, one_mul]
  simp [Complex.mul_im]

private lemma hasDerivAt_pt_line {f : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) (d : ℂ) :
    HasDerivAt (fun t : ℝ => f (w + d * (t : ℂ))) (fderiv ℝ f w d) 0 := by
  have hl : HasDerivAt (fun t : ℝ => w + d * (t : ℂ)) d 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul d).const_add w).congr_deriv (by simp)
  have hfp : HasFDerivAt f (fderiv ℝ f w) (w + d * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hf.hasFDerivAt
  exact hfp.comp_hasDerivAt 0 hl

/-- A radial extension `radialExt x r W` has identically zero magnetic field `magB = 0` on `{r/4 < dist w x}`. -/
lemma radialExt_magB_zero {x : ℂ} {r : ℝ} (hr : 0 < r) {W : Field}
    (hW1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.1 {w | r / 4 < dist w x})
    (hW2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.1 {w | r / 4 < dist w x})
    (hW3 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) W.2.2 {w | r / 4 < dist w x})
    {w : ℂ} (hw : r / 4 < dist w x) : magB (radialExt x r W) w = 0 := by
  let q : ℝ := dist w x
  have hq_pos : 0 < q := by linarith
  have hsub_ne : w - x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hq_pos)
  let zb : ℂ := circleProj x r w
  have hzb_mem : zb ∈ {z : ℂ | r / 4 < dist z x} := by
    have : dist zb x = r := by
      unfold zb circleProj; rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hsub_ne)]
    change r / 4 < dist zb x; linarith only [hr, this]
  let Aθ : ℂ → ℝ := fun z => tangA x W (circleProj x r z) * r
  have hSo : IsOpen {z : ℂ | r / 4 < dist z x} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hcp_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (circleProj x r) {z : ℂ | r / 4 < dist z x} := by
    have hn := norm_sub_contDiffOn x (by linarith only [hr] : 0 < r / 4)
    have h1 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => z - x) {z : ℂ | r / 4 < dist z x} :=
      (contDiff_id.sub contDiff_const).contDiffOn
    have h2 : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (r / dist z x : ℝ) • (z - x)) {z : ℂ | r / 4 < dist z x} :=
      ((contDiffOn_const (c := r)).div hn fun z hz => (lt_trans (div_pos hr (by norm_num : (0 : ℝ) < 4)) hz).ne').smul h1
    refine ((contDiffOn_const (c := x)).add h2).congr fun z _ => ?_
    unfold circleProj; simp only [Complex.real_smul, Complex.ofReal_div, dist_eq_norm]; ring
  have hAθ_d : DifferentiableAt ℝ Aθ w := by
    have hta_cd : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (tangA x W) {z : ℂ | r / 4 < dist z x} := by
      have hn := norm_sub_contDiffOn x (by linarith only [hr] : 0 < r / 4)
      have hre : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (z - x).re) {z : ℂ | r / 4 < dist z x} :=
        (Complex.reCLM.contDiff.of_le le_top).comp_contDiffOn (contDiff_id.sub contDiff_const).contDiffOn
      have him : ContDiffOn ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun z : ℂ => (z - x).im) {z : ℂ | r / 4 < dist z x} :=
        (Complex.imCLM.contDiff.of_le le_top).comp_contDiffOn (contDiff_id.sub contDiff_const).contDiffOn
      have hne : ∀ z ∈ {z : ℂ | r / 4 < dist z x}, dist z x ≠ 0 := fun z hz =>
        (lt_trans (div_pos hr (by norm_num : (0 : ℝ) < 4)) hz).ne'
      exact (((hW2.neg.mul him).add (hW3.mul hre)).div hn hne).congr fun z _ => by
        unfold tangA; simp only [div_eq_mul_inv, dist_eq_norm, Pi.mul_apply, Pi.inv_apply]
    have hmaps : MapsTo (circleProj x r) {z : ℂ | r / 4 < dist z x} {z : ℂ | r / 4 < dist z x} := fun z hz => by
      change r / 4 < dist (circleProj x r z) x
      by_cases hzx : z = x
      · change r / 4 < dist z x at hz; rw [hzx, dist_self] at hz; linarith only [hr, hz]
      · unfold circleProj; rw [dist_eq_norm, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx))]; linarith only [hr]
    exact ((hta_cd.comp hcp_cd hmaps).mul contDiffOn_const).contDiffAt (hSo.mem_nhds hw) |>.differentiableAt smTop_ne_zero
  -- Radial homogeneity: `Aθ(x + t(w - x)) = Aθ(w)` for all `t > 0`, so `(w - x).re ∂_x Aθ + (w - x).im ∂_y Aθ = 0`!
  have hrad0 : (w - x).re * dx Aθ w + (w - x).im * dy Aθ w = 0 := by
    have hconst : (fun t : ℝ => Aθ (w + (w - x) * (t : ℂ))) =ᶠ[nhds 0] fun _ => Aθ w := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      have h1t : 0 < 1 + t := by
        have hlt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
        linarith only [(abs_lt.mp hlt).1]
      have hcp : circleProj x r (w + (w - x) * (t : ℂ)) = circleProj x r w := by
        unfold circleProj
        rw [show w + (w - x) * (t : ℂ) - x = ((1 + t : ℝ) : ℂ) * (w - x) by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t.le, Complex.ofReal_mul]
        have hne1 : ((1 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t.ne'
        congr 1; field_simp [hne1]
      dsimp [Aθ]; rw [hcp]
    have hd := hasDerivAt_pt_line hAθ_d (w - x)
    have hz : fderiv ℝ Aθ w (w - x) = 0 := hd.unique ((hasDerivAt_const 0 (Aθ w)).congr_of_eventuallyEq hconst)
    have hde : w - x = (w - x).re • (1 : ℂ) + (w - x).im • Complex.I := by apply Complex.ext <;> simp
    rw [hde, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz
    have hdx_e : dx Aθ w = fderiv ℝ Aθ w 1 := by
      unfold dx; have h := hasDerivAt_pt_line hAθ_d 1; simp only [one_mul] at h; exact h.deriv
    have hdy_e : dy Aθ w = fderiv ℝ Aθ w Complex.I := by unfold dy; exact (hasDerivAt_pt_line hAθ_d Complex.I).deriv
    rw [hdx_e, hdy_e]; linarith only [hz]
  -- Differentiate `radialExt.2.2 = Aθ * (z - x).re / ‖z - x‖^2` and `radialExt.2.1 = -Aθ * (z - x).im / ‖z - x‖^2`!
  have hρ_d : ∀ d : ℂ, HasDerivAt (fun t : ℝ => ((w + d * (t : ℂ) - x).re ^ 2 + (w + d * (t : ℂ) - x).im ^ 2))
      (2 * (w - x).re * d.re + 2 * (w - x).im * d.im) 0 := fun d => by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul d.re).const_add (w - x).re).pow 2
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul d.im).const_add (w - x).im).pow 2
    refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [Complex.mul_re, Complex.mul_im]; ring)).congr_deriv (by simp only [id]; ring)
  have hns : (w - x).re ^ 2 + (w - x).im ^ 2 = ‖w - x‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hns_pos : 0 < (w - x).re ^ 2 + (w - x).im ^ 2 := by rw [hns, ← dist_eq_norm]; positivity
  have hdx_val : dx (radialExt x r W).2.2 w =
      ((dx Aθ w * (w - x).re + Aθ w) * ((w - x).re ^ 2 + (w - x).im ^ 2) -
        Aθ w * (w - x).re * (2 * (w - x).re)) / ((w - x).re ^ 2 + (w - x).im ^ 2) ^ 2 := by
    have h1 : HasDerivAt (fun t : ℝ => Aθ (w + (t : ℂ))) (dx Aθ w) 0 := by
      have h := hasDerivAt_pt_line hAθ_d 1; simp only [one_mul] at h
      exact h.congr_deriv (by unfold dx; rw [h.deriv])
    have h2 : HasDerivAt (fun t : ℝ => (w + (t : ℂ) - x).re) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (w - x).re).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, id_eq]; ring)
    have h3 : HasDerivAt (fun t : ℝ => (w + (t : ℂ) - x).re ^ 2 + (w + (t : ℂ) - x).im ^ 2) (2 * (w - x).re) 0 := by
      have h := hρ_d 1; simp only [one_mul, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero] at h; exact h
    have hq := (h1.mul h2).div h3 (by simpa [Complex.ofReal_zero] using hns_pos.ne')
    unfold dx
    have heq : (fun t : ℝ => (radialExt x r W).2.2 (w + (t : ℂ))) =
        fun t : ℝ => Aθ (w + (t : ℂ)) * (w + (t : ℂ) - x).re /
          ((w + (t : ℂ) - x).re ^ 2 + (w + (t : ℂ) - x).im ^ 2) := funext fun t => by
      dsimp [radialExt, Aθ]; rw [div_mul_div_comm, ← sq, Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [heq, show (fun t : ℝ => Aθ (w + (t : ℂ)) * (w + (t : ℂ) - x).re /
          ((w + (t : ℂ) - x).re ^ 2 + (w + (t : ℂ) - x).im ^ 2)) =
        ((fun t : ℝ => Aθ (w + (t : ℂ))) * (fun t : ℝ => (w + (t : ℂ) - x).re)) /
          (fun t : ℝ => (w + (t : ℂ) - x).re ^ 2 + (w + (t : ℂ) - x).im ^ 2) from rfl,
      hq.deriv]; simp only [Pi.mul_apply, Complex.ofReal_zero, add_zero, mul_one]; field_simp [hns_pos.ne']; change _ = _; unfold dx; ring
  have hdy_val : dy (radialExt x r W).2.1 w =
      ((-dy Aθ w * (w - x).im - Aθ w) * ((w - x).re ^ 2 + (w - x).im ^ 2) -
        (-Aθ w * (w - x).im) * (2 * (w - x).im)) / ((w - x).re ^ 2 + (w - x).im ^ 2) ^ 2 := by
    have h1 : HasDerivAt (fun t : ℝ => Aθ (w + Complex.I * (t : ℂ))) (dy Aθ w) 0 := by
      have h := hasDerivAt_pt_line hAθ_d Complex.I
      exact h.congr_deriv (by unfold dy; rw [h.deriv])
    have h2 : HasDerivAt (fun t : ℝ => (w + Complex.I * (t : ℂ) - x).im) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (w - x).im).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, id_eq]; ring)
    have h3 : HasDerivAt (fun t : ℝ => (w + Complex.I * (t : ℂ) - x).re ^ 2 + (w + Complex.I * (t : ℂ) - x).im ^ 2)
        (2 * (w - x).im) 0 := by
      have h := hρ_d Complex.I; simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add] at h; exact h
    have hq := (h1.neg.mul h2).div h3 (by simpa [Complex.ofReal_zero] using hns_pos.ne')
    unfold dy
    have heq : (fun t : ℝ => (radialExt x r W).2.1 (w + Complex.I * (t : ℂ))) =
        fun t : ℝ => -Aθ (w + Complex.I * (t : ℂ)) * (w + Complex.I * (t : ℂ) - x).im /
          ((w + Complex.I * (t : ℂ) - x).re ^ 2 + (w + Complex.I * (t : ℂ) - x).im ^ 2) := funext fun t => by
      dsimp [radialExt, Aθ]; rw [neg_mul, div_mul_div_comm, ← sq, Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [heq, show (fun t : ℝ => -Aθ (w + Complex.I * (t : ℂ)) * (w + Complex.I * (t : ℂ) - x).im /
          ((w + Complex.I * (t : ℂ) - x).re ^ 2 + (w + Complex.I * (t : ℂ) - x).im ^ 2)) =
        (-(fun t : ℝ => Aθ (w + Complex.I * (t : ℂ))) * (fun t : ℝ => (w + Complex.I * (t : ℂ) - x).im)) /
          (fun t : ℝ => (w + Complex.I * (t : ℂ) - x).re ^ 2 + (w + Complex.I * (t : ℂ) - x).im ^ 2) from rfl,
      hq.deriv]; simp only [Pi.mul_apply, Pi.neg_apply, Complex.ofReal_zero, mul_zero, add_zero, mul_one]; field_simp [hns_pos.ne']; change _ = _; unfold dy; ring
  unfold magB; rw [hdx_val, hdy_val]; field_simp [hns_pos.ne']
  linear_combination ((w - x).re ^ 2 + (w - x).im ^ 2) * hrad0

end GeoSlowDecay
