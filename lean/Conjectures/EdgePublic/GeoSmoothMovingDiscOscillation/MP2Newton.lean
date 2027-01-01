import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ2Upper
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2DivCurl

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Explicit Biot-Savart convolution potential for compactly supported smooth `ω : ℂ → ℝ`:
    `A₁(w) = -(1/(2π)) ∫ ω(w - u) (u.im / ‖u‖²) du`,
    `A₂(w) = +(1/(2π)) ∫ ω(w - u) (u.re / ‖u‖²) du`. -/
noncomputable def bsA1 (ω : ℂ → ℝ) (w : ℂ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ u : ℂ, ω (w - u) * (u.im / ‖u‖ ^ 2)

noncomputable def bsA2 (ω : ℂ → ℝ) (w : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ u : ℂ, ω (w - u) * (u.re / ‖u‖ ^ 2)

private lemma abs_re_div_norm_sq_le (u : ℂ) : |u.re / ‖u‖ ^ 2| ≤ (‖u‖)⁻¹ := by
  by_cases h0 : u = 0
  · simp [h0]
  · have hp : 0 < ‖u‖ := norm_pos_iff.mpr h0
    rw [abs_div, abs_of_pos (pow_pos hp 2)]
    exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm u) (by positivity)).trans_eq
      (by field_simp [hp.ne'])

private lemma abs_im_div_norm_sq_le (u : ℂ) : |u.im / ‖u‖ ^ 2| ≤ (‖u‖)⁻¹ := by
  by_cases h0 : u = 0
  · simp [h0]
  · have hp : 0 < ‖u‖ := norm_pos_iff.mpr h0
    rw [abs_div, abs_of_pos (pow_pos hp 2)]
    exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm u) (by positivity)).trans_eq
      (by field_simp [hp.ne'])

private lemma integrable_cs_mul_locInt {f K : ℂ → ℝ} (hf : Continuous f) (hsupp : HasCompactSupport f)
    (hKm : Measurable K) (hKloc : ∀ R : ℝ, 0 ≤ R → IntegrableOn K (Metric.closedBall (0 : ℂ) R)) (w : ℂ) :
    Integrable (fun u : ℂ => f (w - u) * K u) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_ball w
  let R₁ : ℝ := max R₀ 1 + 1
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall w R₁).exists_bound_of_continuousOn hf.continuousOn
  have hdom : Integrable ((Metric.closedBall (0 : ℂ) R₁).indicator (fun u => max Mf 0 * |K u|)) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hKloc R₁ (by positivity)).norm.const_mul _
  refine hdom.mono' ((hf.comp (continuous_const.sub continuous_id)).measurable.mul hKm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  by_cases hm : u ∈ Metric.closedBall (0 : ℂ) R₁
  · rw [Set.indicator_of_mem hm, abs_mul]
    have hwu : w - u ∈ Metric.closedBall w R₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hm
    have hωb : |f (w - u)| ≤ max Mf 0 := by
      have h0 := hMf (w - u) hwu; rw [Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
    exact mul_le_mul hωb le_rfl (abs_nonneg _) (le_max_right _ _)
  · rw [Set.indicator_of_notMem hm]
    have hf0 : f (w - u) = 0 := by
      by_contra hn
      have h1 : ‖(w - u) - w‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hR₀ (subset_tsupport f hn)
      have h2 : R₁ < ‖u‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hm)
      rw [show (w - u) - w = -u by ring, norm_neg] at h1
      linarith only [h1, h2, le_max_left R₀ 1]
    simp [hf0]

/-- Helper avoiding `whnf` unfolding of `Classical.choose` in `hasFDerivAt_conv_locInt`. -/
private lemma hasFDerivAt_conv_locInt_aux {ω K : ℂ → ℝ} (hω : ContDiff ℝ smTop ω)
    (hKm : Measurable K)
    (hKloc : ∀ R : ℝ, 0 ≤ R → IntegrableOn K (Metric.closedBall (0 : ℂ) R))
    (w₀ : ℂ) {R₁ M : ℝ} (hR₁_pos : 0 < R₁) (hM_nn : 0 ≤ M)
    (hsupp : HasCompactSupport ω)
    (hzero_ball : ∀ w ∈ Metric.ball w₀ 1, ∀ u, u ∉ Metric.closedBall (0 : ℂ) R₁ →
      ω (w - u) = 0 ∧ dx ω (w - u) = 0 ∧ dy ω (w - u) = 0)
    (hMd : ∀ x ∈ Metric.closedBall w₀ (R₁ + 1), ‖fderiv ℝ ω x‖ ≤ M) :
    HasFDerivAt (fun w => ∫ u : ℂ, ω (w - u) * K u)
      ((∫ u : ℂ, dx ω (w₀ - u) * K u) • Complex.reCLM +
       (∫ u : ℂ, dy ω (w₀ - u) * K u) • Complex.imCLM) w₀ := by
  have hK1 : IntegrableOn (fun u => |K u|) (Metric.closedBall (0 : ℂ) R₁) := (hKloc R₁ hR₁_pos.le).norm
  have hcont_dω : Continuous (fun z => fderiv ℝ ω z) := by
    have hsm : smTop + 1 = smTop := by
      change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
    exact (hω.fderiv_right (by rw [hsm])).continuous
  have hbd_int : Integrable (fun u : ℂ => (Metric.closedBall (0 : ℂ) R₁).indicator (fun u => M * |K u|) u) := by
    rw [integrable_indicator_iff measurableSet_closedBall]; exact hK1.const_mul M
  have hF_meas : ∀ w, AEStronglyMeasurable (fun u => ω (w - u) * K u) volume := fun w =>
    ((hω.continuous.comp (continuous_const.sub continuous_id)).measurable.mul hKm).aestronglyMeasurable
  have hF_int : Integrable (fun u => ω (w₀ - u) * K u) :=
    integrable_cs_mul_locInt hω.continuous hsupp hKm hKloc w₀
  have hi_dx : Integrable (fun u => dx ω (w₀ - u) * K u) :=
    integrable_cs_mul_locInt (contDiff_dx hω).continuous (hasCompactSupport_dx hsupp) hKm hKloc w₀
  have hi_dy : Integrable (fun u => dy ω (w₀ - u) * K u) :=
    integrable_cs_mul_locInt (contDiff_dy hω).continuous (hasCompactSupport_dy hsupp) hKm hKloc w₀
  have hsplit : ∀ u : ℂ, (K u) • fderiv ℝ ω (w₀ - u) =
      (dx ω (w₀ - u) * K u) • Complex.reCLM + (dy ω (w₀ - u) * K u) • Complex.imCLM := fun u => by
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [ContinuousLinearMap.smul_apply, hv, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [← dx_eq_fderiv (hω.differentiable smTop_ne_zero _), ← dy_eq_fderiv (hω.differentiable smTop_ne_zero _)]
    ring
  have hf'_eq : ∫ u : ℂ, (K u) • fderiv ℝ ω (w₀ - u) =
      (∫ u : ℂ, dx ω (w₀ - u) * K u) • Complex.reCLM +
      (∫ u : ℂ, dy ω (w₀ - u) * K u) • Complex.imCLM := by
    simp_rw [hsplit]
    rw [integral_add (hi_dx.smul_const Complex.reCLM) (hi_dy.smul_const Complex.imCLM),
        integral_smul_const, integral_smul_const]
  have hmain : HasFDerivAt (fun w => ∫ u : ℂ, ω (w - u) * K u)
      (∫ u : ℂ, (K u) • fderiv ℝ ω (w₀ - u)) w₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume) (F := fun w u => ω (w - u) * K u) (F' := fun w u => (K u) • fderiv ℝ ω (w - u))
      (bound := fun u => (Metric.closedBall (0 : ℂ) R₁).indicator (fun u => M * |K u|) u)
      (s := Metric.ball w₀ 1) (Metric.ball_mem_nhds w₀ one_pos)
      (Filter.Eventually.of_forall hF_meas) hF_int
      ((hKm.smul (hcont_dω.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u w hw => ?_)
      hbd_int
      (Filter.Eventually.of_forall fun u w _ => ?_)
    · by_cases hm : u ∈ Metric.closedBall (0 : ℂ) R₁
      · rw [Set.indicator_of_mem hm, norm_smul, Real.norm_eq_abs, mul_comm M]
        have hwu : w - u ∈ Metric.closedBall w₀ (R₁ + 1) := by
          have h1 : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have h2 : ‖u‖ ≤ R₁ := by simpa [Metric.mem_closedBall] using hm
          have ht : ‖(w - u) - w₀‖ ≤ ‖w - w₀‖ + ‖u‖ := by
            calc ‖(w - u) - w₀‖ = ‖(w - w₀) - u‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖(w - u) - w₀‖ ≤ R₁ + 1 by linarith only [h1, h2, ht]
        exact mul_le_mul_of_nonneg_left (hMd _ hwu) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hm]
        have hev : ω =ᶠ[𝓝 (w - u)] 0 := by
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds (w - u) (by linarith only [show 0 < 1 - ‖w - w₀‖ from sub_pos.mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hw)] : 0 < 1 - ‖w - w₀‖)) fun y hy => ?_
          have hy' : ‖y - (w - u)‖ < 1 - ‖w - w₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          simpa using (hzero_ball (y + u) (by
            have : ‖(y + u) - w₀‖ < 1 := by
              calc ‖(y + u) - w₀‖ = ‖(y - (w - u)) + (w - w₀)‖ := by congr 1; ring
                _ ≤ ‖y - (w - u)‖ + ‖w - w₀‖ := norm_add_le _ _
                _ < 1 := by linarith only [hy']
            simpa [Metric.mem_ball, dist_eq_norm] using this) u hm).1
        rw [hev.fderiv_eq]; simp
    · have hd_sub : HasFDerivAt (fun w' : ℂ => w' - u) (ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id w).sub_const u
      have hd_c := ((hω.differentiable smTop_ne_zero (w - u)).hasFDerivAt.comp w hd_sub).mul_const (K u)
      have hcomp : K u • (fderiv ℝ ω (w - u)).comp (ContinuousLinearMap.id ℝ ℂ) = K u • fderiv ℝ ω (w - u) := by
        ext v; simp
      exact hcomp ▸ hd_c
  rwa [hf'_eq] at hmain

/-- General smoothness and differentiation under the integral for `w ↦ ∫ ω(w - u) * K u`
    with `ω ∈ C_c^∞(ℂ)` and locally integrable `K : ℂ → ℝ`. -/
lemma hasFDerivAt_conv_locInt {ω K : ℂ → ℝ} (hω : ContDiff ℝ smTop ω)
    (hsupp : HasCompactSupport ω) (hKm : Measurable K)
    (hKloc : ∀ R : ℝ, 0 ≤ R → IntegrableOn K (Metric.closedBall (0 : ℂ) R)) (w₀ : ℂ) :
    HasFDerivAt (fun w => ∫ u : ℂ, ω (w - u) * K u)
      ((∫ u : ℂ, dx ω (w₀ - u) * K u) • Complex.reCLM +
       (∫ u : ℂ, dy ω (w₀ - u) * K u) • Complex.imCLM) w₀ := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_ball w₀
  let R₁ : ℝ := max R₀ 1 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  have hcont_dω : Continuous (fun z => fderiv ℝ ω z) := by
    have hsm : smTop + 1 = smTop := by
      change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
    exact (hω.fderiv_right (by rw [hsm])).continuous
  obtain ⟨Md, hMd⟩ := (isCompact_closedBall w₀ (R₁ + 1)).exists_bound_of_continuousOn hcont_dω.continuousOn
  refine hasFDerivAt_conv_locInt_aux hω hKm hKloc w₀ hR₁_pos (le_max_right Md 0) hsupp ?_ ?_
  · intro w hw u hu
    have hnot : w - u ∉ tsupport ω := fun hm => by
      have h1 : ‖(w - u) - w₀‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hR₀ hm
      have h2 : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h3 : R₁ < ‖u‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hu)
      have ht : ‖u‖ ≤ ‖w - w₀‖ + ‖(w - u) - w₀‖ := by
        calc ‖u‖ = ‖(w - w₀) - ((w - u) - w₀)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      linarith only [h1, h2, h3, ht, le_max_left R₀ 1]
    have hev : ω =ᶠ[𝓝 (w - u)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact ⟨by by_contra hn; exact hnot (subset_tsupport ω hn),
      dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev⟩
  · exact fun x hx => (hMd x hx).trans (le_max_left _ _)

lemma contDiff_conv_locInt {K : ℂ → ℝ} (hKm : Measurable K)
    (hKloc : ∀ R : ℝ, 0 ≤ R → IntegrableOn K (Metric.closedBall (0 : ℂ) R)) :
    ∀ n : ℕ, ∀ {ω : ℂ → ℝ}, ContDiff ℝ smTop ω → HasCompactSupport ω →
      ContDiff ℝ n (fun w => ∫ u : ℂ, ω (w - u) * K u)
  | 0, ω, hω, hsupp => by
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun w =>
        (hasFDerivAt_conv_locInt hω hsupp hKm hKloc w).continuousAt
  | n + 1, ω, hω, hsupp => by
      have hfd : ∀ w, HasFDerivAt (fun w' => ∫ u : ℂ, ω (w' - u) * K u)
          ((∫ u : ℂ, dx ω (w - u) * K u) • Complex.reCLM +
           (∫ u : ℂ, dy ω (w - u) * K u) • Complex.imCLM) w :=
        hasFDerivAt_conv_locInt hω hsupp hKm hKloc
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun w => (hfd w).differentiableAt, by simp, ?_⟩
      have hfeq : fderiv ℝ (fun w' => ∫ u : ℂ, ω (w' - u) * K u) = fun w =>
          (∫ u : ℂ, dx ω (w - u) * K u) • Complex.reCLM +
          (∫ u : ℂ, dy ω (w - u) * K u) • Complex.imCLM :=
        funext fun w => (hfd w).fderiv
      rw [hfeq]
      have h1 := contDiff_conv_locInt hKm hKloc n (contDiff_dx hω) (hasCompactSupport_dx hsupp)
      have h2 := contDiff_conv_locInt hKm hKloc n (contDiff_dy hω) (hasCompactSupport_dy hsupp)
      exact (h1.smul contDiff_const).add (h2.smul contDiff_const)

lemma contDiff_smTop_conv_locInt {K : ℂ → ℝ} (hKm : Measurable K)
    (hKloc : ∀ R : ℝ, 0 ≤ R → IntegrableOn K (Metric.closedBall (0 : ℂ) R))
    {ω : ℂ → ℝ} (hω : ContDiff ℝ smTop ω) (hsupp : HasCompactSupport ω) :
    ContDiff ℝ smTop (fun w => ∫ u : ℂ, ω (w - u) * K u) := by
  change ContDiff ℝ (⊤ : ℕ∞) _
  exact contDiff_infty.mpr fun n => contDiff_conv_locInt hKm hKloc n hω hsupp

lemma dx_conv_locInt {K : ℂ → ℝ} (hKm : Measurable K)
    (hKloc : ∀ R : ℝ, 0 ≤ R → IntegrableOn K (Metric.closedBall (0 : ℂ) R))
    {ω : ℂ → ℝ} (hω : ContDiff ℝ smTop ω) (hsupp : HasCompactSupport ω) (w : ℂ) :
    dx (fun w' => ∫ u : ℂ, ω (w' - u) * K u) w = ∫ u : ℂ, dx ω (w - u) * K u := by
  have hfd := hasFDerivAt_conv_locInt hω hsupp hKm hKloc w
  rw [dx_eq_fderiv hfd.differentiableAt, hfd.fderiv]; simp

lemma dy_conv_locInt {K : ℂ → ℝ} (hKm : Measurable K)
    (hKloc : ∀ R : ℝ, 0 ≤ R → IntegrableOn K (Metric.closedBall (0 : ℂ) R))
    {ω : ℂ → ℝ} (hω : ContDiff ℝ smTop ω) (hsupp : HasCompactSupport ω) (w : ℂ) :
    dy (fun w' => ∫ u : ℂ, ω (w' - u) * K u) w = ∫ u : ℂ, dy ω (w - u) * K u := by
  have hfd := hasFDerivAt_conv_locInt hω hsupp hKm hKloc w
  rw [dy_eq_fderiv hfd.differentiableAt, hfd.fderiv]; simp

private lemma integrableOn_re_inv_norm_sq (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun u : ℂ => u.re / ‖u‖ ^ 2) (Metric.closedBall (0 : ℂ) R) := by
  have hdom := integrableOn_inv_norm_ball (0 : ℂ) hR
  simp only [sub_zero] at hdom
  refine hdom.mono' (Complex.continuous_re.measurable.div (measurable_norm.pow_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact abs_re_div_norm_sq_le u)

private lemma integrableOn_im_inv_norm_sq (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun u : ℂ => u.im / ‖u‖ ^ 2) (Metric.closedBall (0 : ℂ) R) := by
  have hdom := integrableOn_inv_norm_ball (0 : ℂ) hR
  simp only [sub_zero] at hdom
  refine hdom.mono' (Complex.continuous_im.measurable.div (measurable_norm.pow_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact abs_im_div_norm_sq_le u)

lemma contDiff_bsA1 {ω : ℂ → ℝ} (hω : ContDiff ℝ smTop ω) (hsupp : HasCompactSupport ω) :
    ContDiff ℝ smTop (bsA1 ω) :=
  contDiff_const.mul (contDiff_smTop_conv_locInt
    (Complex.continuous_im.measurable.div (measurable_norm.pow_const 2))
    integrableOn_im_inv_norm_sq hω hsupp)

lemma contDiff_bsA2 {ω : ℂ → ℝ} (hω : ContDiff ℝ smTop ω) (hsupp : HasCompactSupport ω) :
    ContDiff ℝ smTop (bsA2 ω) :=
  contDiff_const.mul (contDiff_smTop_conv_locInt
    (Complex.continuous_re.measurable.div (measurable_norm.pow_const 2))
    integrableOn_re_inv_norm_sq hω hsupp)

/-- `L^∞` bound on `bsA1` and `bsA2` from support in `closedBall z₀ R` and `|ω| ≤ M`. -/
lemma bsA_norm_bound {ω : ℂ → ℝ} (hω : Continuous ω) {z₀ : ℂ} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hsupp : ∀ z, z ∉ Metric.closedBall z₀ R → ω z = 0)
    (hbdd : ∀ z, |ω z| ≤ M) :
    ∀ w ∈ Metric.closedBall z₀ R,
      |bsA1 ω w| ≤ 2 * R * M ∧ |bsA2 ω w| ≤ 2 * R * M := by
  intro w hw
  have hinv_dom : IntegrableOn (fun u : ℂ => (‖u‖)⁻¹) (Metric.closedBall (0 : ℂ) (2 * R)) := by
    have h0 := integrableOn_inv_norm_ball (0 : ℂ) (by linarith only [hR] : 0 ≤ 2 * R)
    simpa only [sub_zero] using h0
  have hdom : IntegrableOn (fun u : ℂ => M * (‖u‖)⁻¹) (Metric.closedBall (0 : ℂ) (2 * R)) :=
    hinv_dom.const_mul M
  have hbd_int : ∀ k : ℂ → ℝ, Measurable k → (∀ u, |k u| ≤ (‖u‖)⁻¹) →
      |∫ u : ℂ, ω (w - u) * k u| ≤ 4 * Real.pi * R * M := fun k hk hkb => by
    have hzero : ∀ u, u ∉ Metric.closedBall (0 : ℂ) (2 * R) → ω (w - u) * k u = 0 := fun u hu => by
      have hn : R < ‖(w - u) - z₀‖ := by
        have hu' : 2 * R < ‖u‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall] using hu)
        have hw' : ‖w - z₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have ht : ‖u‖ ≤ ‖(w - u) - z₀‖ + ‖w - z₀‖ := by
          calc ‖u‖ = ‖(w - z₀) - ((w - u) - z₀)‖ := by congr 1; ring
            _ ≤ ‖w - z₀‖ + ‖(w - u) - z₀‖ := norm_sub_le _ _
            _ = ‖(w - u) - z₀‖ + ‖w - z₀‖ := add_comm _ _
        linarith only [ht, hu', hw']
      rw [hsupp (w - u) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hn), zero_mul]
    rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm]
    calc |∫ u in Metric.closedBall (0 : ℂ) (2 * R), ω (w - u) * k u|
        ≤ ∫ u in Metric.closedBall (0 : ℂ) (2 * R), |ω (w - u) * k u| := by
          rw [← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Real.norm_eq_abs])
      _ ≤ ∫ u in Metric.closedBall (0 : ℂ) (2 * R), M * (‖u‖)⁻¹ := by
          refine setIntegral_mono_on ?_ hdom measurableSet_closedBall fun u _ => ?_
          · refine hdom.mono' ((hω.comp (continuous_const.sub continuous_id)).measurable.mul hk).abs.aestronglyMeasurable
              (Filter.Eventually.of_forall fun u => by
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact mul_le_mul (hbdd _) (hkb u) (abs_nonneg _) hM)
          · rw [abs_mul]; exact mul_le_mul (hbdd _) (hkb u) (abs_nonneg _) hM
      _ = M * (2 * Real.pi * (2 * R)) := by
          rw [integral_const_mul]
          have := integral_inv_norm_ball (0 : ℂ) (by linarith only [hR] : 0 ≤ 2 * R)
          simp only [sub_zero] at this; rw [this]
      _ = 4 * Real.pi * R * M := by ring
  constructor
  · dsimp [bsA1]; rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hb1 := hbd_int (fun u => u.im / ‖u‖ ^ 2) (Complex.continuous_im.measurable.div (measurable_norm.pow_const 2)) abs_im_div_norm_sq_le
    calc (1 / (2 * Real.pi)) * |∫ u, ω (w - u) * (u.im / ‖u‖ ^ 2)|
        ≤ (1 / (2 * Real.pi)) * (4 * Real.pi * R * M) := mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = 2 * R * M := by field_simp [Real.pi_pos.ne']; ring
  · dsimp [bsA2]; rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hb2 := hbd_int (fun u => u.re / ‖u‖ ^ 2) (Complex.continuous_re.measurable.div (measurable_norm.pow_const 2)) abs_re_div_norm_sq_le
    calc (1 / (2 * Real.pi)) * |∫ u, ω (w - u) * (u.re / ‖u‖ ^ 2)|
        ≤ (1 / (2 * Real.pi)) * (4 * Real.pi * R * M) := mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = 2 * R * M := by field_simp [Real.pi_pos.ne']; ring

private lemma polar_integrable_of_bound' {G : ℂ → ℝ} {R' M : ℝ} (_hR' : 0 ≤ R') (_hM : 0 ≤ M)
    (hGm : Measurable G)
    (hzero : ∀ u : ℂ, R' < ‖u‖ → G u = 0)
    (hbd : ∀ u : ℂ, ‖u‖ ≤ R' → |G u| ≤ M * (‖u‖)⁻¹) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * G (Complex.polarCoord.symm p)) Complex.polarCoord.target volume := by
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) R' ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hdom : Integrable (S.indicator fun _ : ℝ × ℝ => M) volume := by
    rw [integrable_indicator_iff hS_meas]
    refine integrableOn_const ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hpol_c : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
      funext fun p => by simp [Complex.polarCoord_symm_apply]
    rw [heq]; fun_prop
  refine (hdom.integrableOn).mono'
    (measurable_fst.mul (hGm.comp hpol_c.measurable)).aestronglyMeasurable
    ((ae_restrict_mem Complex.polarCoord.open_target.measurableSet).mono fun p hp => by
      have hp1 : 0 < p.1 := hp.1
      have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by simp [Complex.polarCoord_symm_apply, abs_of_pos hp1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp1]
      by_cases hm : p.1 ≤ R'
      · rw [Set.indicator_of_mem (show p ∈ S from ⟨⟨hp1, hm⟩, hp.2⟩)]
        calc p.1 * |G (Complex.polarCoord.symm p)|
            ≤ p.1 * (M * (‖Complex.polarCoord.symm p‖)⁻¹) :=
              mul_le_mul_of_nonneg_left (hbd _ (by rw [hn]; exact hm)) hp1.le
          _ = M := by rw [hn]; field_simp [hp1.ne']
      · rw [Set.indicator_of_notMem (show p ∉ S from fun h => hm h.1.2),
            hzero _ (by rw [hn]; exact lt_of_not_ge hm), abs_zero, mul_zero])

/-- Polar-coordinate fundamental identity:
    `∫_ℂ (dx φ (w - u) * u.re / ‖u‖² + dy φ (w - u) * u.im / ‖u‖²) du = 2π φ(w)` for `φ ∈ C_c^∞(ℂ)`. -/
lemma integral_grad_dot_newton {φ : ℂ → ℝ} (hφ : ContDiff ℝ smTop φ) (hsupp : HasCompactSupport φ) (w : ℂ) :
    ∫ u : ℂ, (dx φ (w - u) * (u.re / ‖u‖ ^ 2) + dy φ (w - u) * (u.im / ‖u‖ ^ 2)) = 2 * Real.pi * φ w := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball w
  let R' : ℝ := max R 1 + 1
  have hR'_pos : 0 < R' := by positivity
  have hzero : ∀ u, R' ≤ ‖u‖ → φ (w - u) = 0 := fun u hu => by
    by_contra hn
    have hm : w - u ∈ Metric.ball w R := hR (subset_tsupport φ hn)
    have h1 : ‖u‖ < R := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hm
    linarith only [h1, hu, le_max_left R 1]
  have hev_zero : ∀ u, R' < ‖u‖ → φ =ᶠ[𝓝 (w - u)] fun _ => 0 := fun u hu =>
    Filter.eventually_of_mem (Metric.ball_mem_nhds (w - u) (sub_pos.mpr hu)) fun y hy => by
      simpa using hzero (w - y) (by
        have h1 : ‖y - (w - u)‖ < ‖u‖ - R' := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have ht : ‖u‖ ≤ ‖w - y‖ + ‖y - (w - u)‖ := by
          calc ‖u‖ = ‖(w - y) + (y - (w - u))‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        linarith only [ht, h1])
  let F : ℂ → ℝ := fun u => dx φ (w - u) * (u.re / ‖u‖ ^ 2) + dy φ (w - u) * (u.im / ‖u‖ ^ 2)
  have hF_zero : ∀ u, R' < ‖u‖ → F u = 0 := fun u hu => by
    have hev := hev_zero u hu
    simp [F, dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev]
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall w R').exists_bound_of_continuousOn (contDiff_dx hφ).continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall w R').exists_bound_of_continuousOn (contDiff_dy hφ).continuous.continuousOn
  have hF_bd : ∀ u, ‖u‖ ≤ R' → |F u| ≤ (max M1 0 + max M2 0) * (‖u‖)⁻¹ := fun u hu => by
    have hwu : w - u ∈ Metric.closedBall w R' := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hu
    have hb1 : |dx φ (w - u)| ≤ max M1 0 := by
      have h0 := hM1 (w - u) hwu; rw [Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
    have hb2 : |dy φ (w - u)| ≤ max M2 0 := by
      have h0 := hM2 (w - u) hwu; rw [Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
    calc |F u|
        ≤ |dx φ (w - u)| * |u.re / ‖u‖ ^ 2| + |dy φ (w - u)| * |u.im / ‖u‖ ^ 2| := by
          have := abs_add_le (dx φ (w - u) * (u.re / ‖u‖ ^ 2)) (dy φ (w - u) * (u.im / ‖u‖ ^ 2))
          rwa [abs_mul, abs_mul] at this
      _ ≤ max M1 0 * (‖u‖)⁻¹ + max M2 0 * (‖u‖)⁻¹ := add_le_add (mul_le_mul hb1 (abs_re_div_norm_sq_le u) (abs_nonneg _) (le_max_right _ _))
            (mul_le_mul hb2 (abs_im_div_norm_sq_le u) (abs_nonneg _) (le_max_right _ _))
      _ = (max M1 0 + max M2 0) * (‖u‖)⁻¹ := by ring
  have hF_m : Measurable F :=
    (((contDiff_dx hφ).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
      (Complex.continuous_re.measurable.div (measurable_norm.pow_const 2))).add
    (((contDiff_dy hφ).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
      (Complex.continuous_im.measurable.div (measurable_norm.pow_const 2)))
  have hF_pol_i : IntegrableOn (fun p : ℝ × ℝ => p.1 * F (Complex.polarCoord.symm p)) Complex.polarCoord.target volume :=
    polar_integrable_of_bound' hR'_pos.le (by positivity) hF_m hF_zero hF_bd
  rw [← Complex.integral_comp_polarCoord_symm]
  have hinner : ∀ θ : ℝ, ∫ r in Set.Ioi (0 : ℝ), r * F (Complex.polarCoord.symm (r, θ)) = φ w := fun θ => by
    let g : ℝ → ℝ := fun s => φ (w - (s : ℂ) * Complex.exp (Complex.I * θ))
    have hftc_eq : ∀ r ∈ Set.Ioi (0 : ℝ), r * F (Complex.polarCoord.symm (r, θ)) = -deriv g r := fun r hr => by
      have hp1 : 0 < r := hr
      let e : ℂ := Complex.exp (Complex.I * θ)
      have he_re : e.re = Real.cos θ := by
        dsimp [e]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have he_im : e.im = Real.sin θ := by
        dsimp [e]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      have hsym : Complex.polarCoord.symm (r, θ) = (r : ℂ) * e := by
        dsimp [e]; rw [Complex.polarCoord_symm_apply, mul_comm Complex.I, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      have hd_lin : HasDerivAt (fun s : ℝ => w - (s : ℂ) * e) (-e) r := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e).neg.const_add w
        simpa [sub_eq_add_neg] using h1
      have hd_comp := ((hφ.differentiable smTop_ne_zero (w - (r : ℂ) * e)).hasFDerivAt.comp_hasDerivAt r hd_lin).deriv
      have hsplit : -e = (-Real.cos θ) • (1 : ℂ) + (-Real.sin θ) • Complex.I := by
        apply Complex.ext <;>
          (simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, he_re, he_im]; ring)
      rw [show fderiv ℝ φ (w - (r : ℂ) * e) (-e) = -Real.cos θ * dx φ (w - (r : ℂ) * e) + -Real.sin θ * dy φ (w - (r : ℂ) * e) by
        conv_lhs => arg 2; rw [hsplit]
        rw [map_add, map_smul, map_smul, ← dx_eq_fderiv (hφ.differentiable smTop_ne_zero _),
            ← dy_eq_fderiv (hφ.differentiable smTop_ne_zero _)]; simp [smul_eq_mul]] at hd_comp
      have hre_p : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
        rw [hsym]; simp [he_re]
      have him_p : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
        rw [hsym]; simp [he_im]
      have hn_p : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [hsym, norm_mul, Complex.norm_of_nonneg hp1.le,
          show ‖e‖ = 1 by dsimp [e]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I], mul_one]
      dsimp [F, g]; rw [hre_p, him_p, hn_p, hsym, show deriv (fun s : ℝ => φ (w - (s : ℂ) * e)) r = _ from hd_comp]
      field_simp [hp1.ne']; ring
    have hsub_eq : ∫ r in Set.Ioi (0 : ℝ), r * F (Complex.polarCoord.symm (r, θ)) = ∫ r in (0 : ℝ)..R', -deriv g r := by
      rw [intervalIntegral.integral_of_le hR'_pos.le, setIntegral_congr_fun measurableSet_Ioi hftc_eq]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Set.Ioc_subset_Ioi_self (Filter.Eventually.of_forall fun r hr => ?_)
      have hgt : R' < r := lt_of_not_ge fun hle => hr.2 ⟨hr.1, hle⟩
      have hev : g =ᶠ[𝓝 r] fun _ => 0 := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => hzero _ ?_
        rw [norm_mul, Complex.norm_of_nonneg (by linarith only [hR'_pos, show R' < s from hs]),
          show ‖Complex.exp (Complex.I * θ)‖ = 1 by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I], mul_one]
        exact (show R' < s from hs).le
      rw [hev.deriv_eq, deriv_const, neg_zero]
    rw [hsub_eq]
    have hg_cd : ContDiff ℝ smTop g :=
      hφ.comp (contDiff_const.sub (Complex.ofRealCLM.contDiff.mul contDiff_const))
    have hd_all : ∀ s ∈ Set.uIcc (0 : ℝ) R', HasDerivAt (fun t : ℝ => -g t) (-deriv g s) s := fun s _ =>
      (hg_cd.differentiable smTop_ne_zero s).hasDerivAt.neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_all
      ((hg_cd.continuous_deriv one_le_smTop).neg.intervalIntegrable _ _)]
    have hend : g R' = 0 := hzero _ (by
      rw [norm_mul, Complex.norm_of_nonneg hR'_pos.le,
        show ‖Complex.exp (Complex.I * θ)‖ = 1 by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I], mul_one])
    simp [g, hend]
  change ∫ p in Complex.polarCoord.target, p.1 * F (Complex.polarCoord.symm p) = _
  rw [show Complex.polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod]
  change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * F (Complex.polarCoord.symm p) ∂(volume.prod volume) = _
  have hF_pol_prod : IntegrableOn (fun p : ℝ × ℝ => p.1 * F (Complex.polarCoord.symm p))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    convert hF_pol_i; rfl
  rw [MeasureTheory.setIntegral_prod _ hF_pol_prod,
      MeasureTheory.integral_integral_swap (by
        change Integrable (Function.uncurry fun x y => (x, y).1 * F (Complex.polarCoord.symm (x, y))) _
        rw [Measure.prod_restrict]; exact hF_pol_prod)]
  simp_rw [hinner]
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]
  ring

/-- `∫_ℂ (dy φ (w - u) * u.re / ‖u‖² - dx φ (w - u) * u.im / ‖u‖²) du = 0` for `φ ∈ C_c^∞(ℂ)`. -/
lemma integral_perp_grad_dot_newton {φ : ℂ → ℝ} (hφ : ContDiff ℝ smTop φ) (hsupp : HasCompactSupport φ) (w : ℂ) :
    ∫ u : ℂ, (dy φ (w - u) * (u.re / ‖u‖ ^ 2) - dx φ (w - u) * (u.im / ‖u‖ ^ 2)) = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball w
  let R' : ℝ := max R 1 + 1
  have hR'_pos : 0 < R' := by positivity
  have hzero : ∀ u, R' ≤ ‖u‖ → φ (w - u) = 0 := fun u hu => by
    by_contra hn
    have hm : w - u ∈ Metric.ball w R := hR (subset_tsupport φ hn)
    have h1 : ‖u‖ < R := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hm
    linarith only [h1, hu, le_max_left R 1]
  let F : ℂ → ℝ := fun u => dy φ (w - u) * (u.re / ‖u‖ ^ 2) - dx φ (w - u) * (u.im / ‖u‖ ^ 2)
  have hF_zero : ∀ u, R' < ‖u‖ → F u = 0 := fun u hu => by
    have hev : φ =ᶠ[𝓝 (w - u)] fun _ => 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (w - u) (sub_pos.mpr hu)) fun y hy => by
        simpa using hzero (w - y) (by
          have h1 : ‖y - (w - u)‖ < ‖u‖ - R' := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          have ht : ‖u‖ ≤ ‖w - y‖ + ‖y - (w - u)‖ := by
            calc ‖u‖ = ‖(w - y) + (y - (w - u))‖ := by congr 1; ring
              _ ≤ _ := norm_add_le _ _
          linarith only [ht, h1])
    simp [F, dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev]
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall w R').exists_bound_of_continuousOn (contDiff_dx hφ).continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall w R').exists_bound_of_continuousOn (contDiff_dy hφ).continuous.continuousOn
  have hF_bd : ∀ u, ‖u‖ ≤ R' → |F u| ≤ (max M2 0 + max M1 0) * (‖u‖)⁻¹ := fun u hu => by
    have hwu : w - u ∈ Metric.closedBall w R' := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hu
    have hb1 : |dx φ (w - u)| ≤ max M1 0 := by
      have h0 := hM1 (w - u) hwu; rw [Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
    have hb2 : |dy φ (w - u)| ≤ max M2 0 := by
      have h0 := hM2 (w - u) hwu; rw [Real.norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
    calc |F u|
        ≤ |dy φ (w - u)| * |u.re / ‖u‖ ^ 2| + |dx φ (w - u)| * |u.im / ‖u‖ ^ 2| := by
          have := abs_sub (dy φ (w - u) * (u.re / ‖u‖ ^ 2)) (dx φ (w - u) * (u.im / ‖u‖ ^ 2))
          rwa [abs_mul, abs_mul] at this
      _ ≤ max M2 0 * (‖u‖)⁻¹ + max M1 0 * (‖u‖)⁻¹ := add_le_add (mul_le_mul hb2 (abs_re_div_norm_sq_le u) (abs_nonneg _) (le_max_right _ _))
            (mul_le_mul hb1 (abs_im_div_norm_sq_le u) (abs_nonneg _) (le_max_right _ _))
      _ = (max M2 0 + max M1 0) * (‖u‖)⁻¹ := by ring
  have hF_m : Measurable F :=
    (((contDiff_dy hφ).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
      (Complex.continuous_re.measurable.div (measurable_norm.pow_const 2))).sub
    (((contDiff_dx hφ).continuous.comp (continuous_const.sub continuous_id)).measurable.mul
      (Complex.continuous_im.measurable.div (measurable_norm.pow_const 2)))
  have hF_pol_i : IntegrableOn (fun p : ℝ × ℝ => p.1 * F (Complex.polarCoord.symm p)) Complex.polarCoord.target volume :=
    polar_integrable_of_bound' hR'_pos.le (by positivity) hF_m hF_zero hF_bd
  rw [← Complex.integral_comp_polarCoord_symm]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ), ∫ θ in Set.Ioo (-Real.pi) Real.pi, r * F (Complex.polarCoord.symm (r, θ)) = 0 := fun r hr => by
    have hp1 : 0 < r := hr
    let g : ℝ → ℝ := fun θ => φ (w - (r : ℂ) * Complex.exp (Complex.I * θ))
    have hftc_eq : ∀ θ : ℝ, r * F (Complex.polarCoord.symm (r, θ)) = -(1 / r) * deriv g θ := fun θ => by
      let e : ℂ := Complex.exp (Complex.I * θ)
      have he_re : e.re = Real.cos θ := by
        dsimp [e]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      have he_im : e.im = Real.sin θ := by
        dsimp [e]; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      have hsym : Complex.polarCoord.symm (r, θ) = (r : ℂ) * e := by
        dsimp [e]; rw [Complex.polarCoord_symm_apply, mul_comm Complex.I, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      have hd_lin : HasDerivAt (fun t : ℝ => w - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
          (-(r : ℂ) * (Complex.I * e)) θ := by
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
        have h2 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))) (e * Complex.I) θ :=
          (Complex.hasDerivAt_exp _).comp θ h1
        have h3 := (h2.const_mul (r : ℂ)).neg.const_add w
        have h4 : -(r : ℂ) * (Complex.I * e) = -((r : ℂ) * (e * Complex.I)) := by ring
        rw [h4]; simpa [sub_eq_add_neg] using h3
      have hd_comp := ((hφ.differentiable smTop_ne_zero (w - (r : ℂ) * e)).hasFDerivAt.comp_hasDerivAt θ hd_lin).deriv
      have hsplit : -(r : ℂ) * (Complex.I * e) =
          (r * Real.sin θ) • (1 : ℂ) + (-(r * Real.cos θ)) • Complex.I := by
        apply Complex.ext <;>
          (simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, he_re, he_im]; ring)
      rw [show fderiv ℝ φ (w - (r : ℂ) * e) (-(r : ℂ) * (Complex.I * e)) =
          (r * Real.sin θ) * dx φ (w - (r : ℂ) * e) + (-(r * Real.cos θ)) * dy φ (w - (r : ℂ) * e) by
        conv_lhs => arg 2; rw [hsplit]
        rw [map_add, map_smul, map_smul, ← dx_eq_fderiv (hφ.differentiable smTop_ne_zero _),
            ← dy_eq_fderiv (hφ.differentiable smTop_ne_zero _)]; simp [smul_eq_mul]] at hd_comp
      have hre_p : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
        rw [hsym]; simp [he_re]
      have him_p : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
        rw [hsym]; simp [he_im]
      have hn_p : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [hsym, norm_mul, Complex.norm_of_nonneg hp1.le,
          show ‖e‖ = 1 by dsimp [e]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I], mul_one]
      dsimp [F, g]; rw [hre_p, him_p, hn_p, hsym, show deriv (fun t : ℝ => φ (w - (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) θ = _ from hd_comp]
      field_simp [hp1.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioo (fun θ _ => hftc_eq θ),
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hg_cd : ContDiff ℝ smTop g :=
      hφ.comp (contDiff_const.sub (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))))
    have hd_all : ∀ s ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => -(1 / r) * g t) (-(1 / r) * deriv g s) s := fun s _ =>
      (hg_cd.differentiable smTop_ne_zero s).hasDerivAt.const_mul (-(1 / r))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_all
      ((continuous_const.mul (hg_cd.continuous_deriv one_le_smTop)).intervalIntegrable _ _)]
    have hper : g Real.pi = g (-Real.pi) := by
      dsimp [g]
      have h1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      have h2 : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
        rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I]; simp
      rw [h1, h2]
    rw [hper, sub_self]
  change ∫ p in Complex.polarCoord.target, p.1 * F (Complex.polarCoord.symm p) = 0
  rw [show Complex.polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod]
  change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * F (Complex.polarCoord.symm p) ∂(volume.prod volume) = 0
  have hF_pol_prod : IntegrableOn (fun p : ℝ × ℝ => p.1 * F (Complex.polarCoord.symm p))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    convert hF_pol_i; rfl
  rw [MeasureTheory.setIntegral_prod _ hF_pol_prod,
      setIntegral_eq_zero_of_forall_eq_zero hinner]

lemma bsA_div_zero {ω : ℂ → ℝ} (hω : ContDiff ℝ smTop ω) (hsupp : HasCompactSupport ω) (w : ℂ) :
    dx (bsA1 ω) w + dy (bsA2 ω) w = 0 := by
  let Ki : ℂ → ℝ := fun u => u.im / ‖u‖ ^ 2
  let Kr : ℂ → ℝ := fun u => u.re / ‖u‖ ^ 2
  have hKi_m : Measurable Ki := Complex.continuous_im.measurable.div (measurable_norm.pow_const 2)
  have hKr_m : Measurable Kr := Complex.continuous_re.measurable.div (measurable_norm.pow_const 2)
  have hcm_x : ∀ (c : ℝ) (f : ℂ → ℝ), Differentiable ℝ f → ∀ w, dx (fun w' => c * f w') w = c * dx f w :=
    fun c f hf w => by
      dsimp [dx]
      have h1 := ((hasDerivAt_x_comp (hf w)).const_mul c).deriv
      have h2 := dx_eq_fderiv (hf w)
      exact h1.trans (congrArg (c * ·) h2.symm)
  have hcm_y : ∀ (c : ℝ) (f : ℂ → ℝ), Differentiable ℝ f → ∀ w, dy (fun w' => c * f w') w = c * dy f w :=
    fun c f hf w => by
      dsimp [dy]
      have h1 := ((hasDerivAt_y_comp (hf w)).const_mul c).deriv
      have h2 := dy_eq_fderiv (hf w)
      exact h1.trans (congrArg (c * ·) h2.symm)
  have h1 : dx (bsA1 ω) w = -(1 / (2 * Real.pi)) * ∫ u, dx ω (w - u) * Ki u := by
    have hcd := contDiff_smTop_conv_locInt hKi_m integrableOn_im_inv_norm_sq hω hsupp
    rw [show bsA1 ω = fun w' => -(1 / (2 * Real.pi)) * ∫ u, ω (w' - u) * Ki u from rfl,
        hcm_x _ _ (hcd.differentiable smTop_ne_zero) w]
    congr 1
    exact dx_conv_locInt hKi_m integrableOn_im_inv_norm_sq hω hsupp w
  have h2 : dy (bsA2 ω) w = (1 / (2 * Real.pi)) * ∫ u, dy ω (w - u) * Kr u := by
    have hcd := contDiff_smTop_conv_locInt hKr_m integrableOn_re_inv_norm_sq hω hsupp
    rw [show bsA2 ω = fun w' => (1 / (2 * Real.pi)) * ∫ u, ω (w' - u) * Kr u from rfl,
        hcm_y _ _ (hcd.differentiable smTop_ne_zero) w]
    congr 1
    exact dy_conv_locInt hKr_m integrableOn_re_inv_norm_sq hω hsupp w
  have hi1 : Integrable (fun u : ℂ => dy ω (w - u) * Kr u) :=
    integrable_cs_mul_locInt (contDiff_dy hω).continuous (hasCompactSupport_dy hsupp)
      hKr_m integrableOn_re_inv_norm_sq w
  have hi2 : Integrable (fun u : ℂ => dx ω (w - u) * Ki u) :=
    integrable_cs_mul_locInt (contDiff_dx hω).continuous (hasCompactSupport_dx hsupp)
      hKi_m integrableOn_im_inv_norm_sq w
  rw [h1, h2]
  have hcomb : (∫ u, dy ω (w - u) * Kr u) - (∫ u, dx ω (w - u) * Ki u) = 0 := by
    rw [← integral_sub hi1 hi2]
    exact integral_perp_grad_dot_newton hω hsupp w
  have heq : (∫ u, dy ω (w - u) * Kr u) = (∫ u, dx ω (w - u) * Ki u) :=
    sub_eq_zero.mp hcomb
  rw [heq]; ring

lemma bsA_curl_eq {ω : ℂ → ℝ} (hω : ContDiff ℝ smTop ω) (hsupp : HasCompactSupport ω) (w : ℂ) :
    dx (bsA2 ω) w - dy (bsA1 ω) w = ω w := by
  let Ki : ℂ → ℝ := fun u => u.im / ‖u‖ ^ 2
  let Kr : ℂ → ℝ := fun u => u.re / ‖u‖ ^ 2
  have hKi_m : Measurable Ki := Complex.continuous_im.measurable.div (measurable_norm.pow_const 2)
  have hKr_m : Measurable Kr := Complex.continuous_re.measurable.div (measurable_norm.pow_const 2)
  have hcm_x : ∀ (c : ℝ) (f : ℂ → ℝ), Differentiable ℝ f → ∀ w, dx (fun w' => c * f w') w = c * dx f w :=
    fun c f hf w => by
      dsimp [dx]
      exact ((hasDerivAt_x_comp (hf w)).const_mul c).deriv.trans (congrArg (c * ·) (dx_eq_fderiv (hf w)).symm)
  have hcm_y : ∀ (c : ℝ) (f : ℂ → ℝ), Differentiable ℝ f → ∀ w, dy (fun w' => c * f w') w = c * dy f w :=
    fun c f hf w => by
      dsimp [dy]
      exact ((hasDerivAt_y_comp (hf w)).const_mul c).deriv.trans (congrArg (c * ·) (dy_eq_fderiv (hf w)).symm)
  have h1 : dx (bsA2 ω) w = (1 / (2 * Real.pi)) * ∫ u, dx ω (w - u) * Kr u := by
    have hcd := contDiff_smTop_conv_locInt hKr_m integrableOn_re_inv_norm_sq hω hsupp
    rw [show bsA2 ω = fun w' => (1 / (2 * Real.pi)) * ∫ u, ω (w' - u) * Kr u from rfl,
        hcm_x _ _ (hcd.differentiable smTop_ne_zero) w]
    congr 1
    exact dx_conv_locInt hKr_m integrableOn_re_inv_norm_sq hω hsupp w
  have h2 : dy (bsA1 ω) w = -(1 / (2 * Real.pi)) * ∫ u, dy ω (w - u) * Ki u := by
    have hcd := contDiff_smTop_conv_locInt hKi_m integrableOn_im_inv_norm_sq hω hsupp
    rw [show bsA1 ω = fun w' => -(1 / (2 * Real.pi)) * ∫ u, ω (w' - u) * Ki u from rfl,
        hcm_y _ _ (hcd.differentiable smTop_ne_zero) w]
    congr 1
    exact dy_conv_locInt hKi_m integrableOn_im_inv_norm_sq hω hsupp w
  have hi1 : Integrable (fun u : ℂ => dx ω (w - u) * Kr u) :=
    integrable_cs_mul_locInt (contDiff_dx hω).continuous (hasCompactSupport_dx hsupp)
      hKr_m integrableOn_re_inv_norm_sq w
  have hi2 : Integrable (fun u : ℂ => dy ω (w - u) * Ki u) :=
    integrable_cs_mul_locInt (contDiff_dy hω).continuous (hasCompactSupport_dy hsupp)
      hKi_m integrableOn_im_inv_norm_sq w
  have hcomb : (∫ u, dx ω (w - u) * Kr u) + (∫ u, dy ω (w - u) * Ki u) = 2 * Real.pi * ω w := by
    rw [← integral_add hi1 hi2]
    exact integral_grad_dot_newton hω hsupp w
  rw [h1, h2]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc (1 / (2 * Real.pi)) * (∫ u, dx ω (w - u) * Kr u) -
        -(1 / (2 * Real.pi)) * (∫ u, dy ω (w - u) * Ki u)
      = (1 / (2 * Real.pi)) * ((∫ u, dx ω (w - u) * Kr u) +
          (∫ u, dy ω (w - u) * Ki u)) := by ring
    _ = (1 / (2 * Real.pi)) * (2 * Real.pi * ω w) := by rw [hcomb]
    _ = ω w := by field_simp [hpi]

end GeoMovingDisc
