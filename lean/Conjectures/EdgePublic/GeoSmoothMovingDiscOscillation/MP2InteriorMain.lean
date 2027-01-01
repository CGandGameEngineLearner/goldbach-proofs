import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Interior
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2InteriorPDE
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2InteriorBoot

open MeasureTheory Filter Topology
open scoped Classical

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

private lemma dx_add' {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dx (fun w => f w + g w) z = dx f z + dx g z := by
  rw [dx_eq_fderiv (hf z), dx_eq_fderiv (hg z)]
  exact ((hasDerivAt_x_comp (hf z)).add (hasDerivAt_x_comp (hg z))).deriv

private lemma dy_add' {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dy (fun w => f w + g w) z = dy f z + dy g z := by
  rw [dy_eq_fderiv (hf z), dy_eq_fderiv (hg z)]
  exact ((hasDerivAt_y_comp (hf z)).add (hasDerivAt_y_comp (hg z))).deriv

private lemma dx_sub' {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dx (fun w => f w - g w) z = dx f z - dx g z := by
  rw [dx_eq_fderiv (hf z), dx_eq_fderiv (hg z)]
  exact ((hasDerivAt_x_comp (hf z)).sub (hasDerivAt_x_comp (hg z))).deriv

private lemma dy_sub' {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    dy (fun w => f w - g w) z = dy f z - dy g z := by
  rw [dy_eq_fderiv (hf z), dy_eq_fderiv (hg z)]
  exact ((hasDerivAt_y_comp (hf z)).sub (hasDerivAt_y_comp (hg z))).deriv

private lemma dx_cmul' (c : ℝ) {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    dx (fun w => c * f w) z = c * dx f z := by
  rw [dx_eq_fderiv (hf z)]
  exact ((hasDerivAt_x_comp (hf z)).const_mul c).deriv

private lemma dy_cmul' (c : ℝ) {f : ℂ → ℝ} (hf : Differentiable ℝ f) (z : ℂ) :
    dy (fun w => c * f w) z = c * dy f z := by
  rw [dy_eq_fderiv (hf z)]
  exact ((hasDerivAt_y_comp (hf z)).const_mul c).deriv

private lemma hcov_sc_helper {U : Field} {K : ℝ} (hK_pos : 0 < K) (z₀ : ℂ) (hU : ContDiff ℝ smTop U.1) (w : ℂ) :
    covX (fun w => U.1 (z₀ + w / (K : ℂ)), fun w => U.2.1 (z₀ + w / (K : ℂ)) / K, fun w => U.2.2 (z₀ + w / (K : ℂ)) / K) w =
      covX U (z₀ + w / (K : ℂ)) / (K : ℂ) ∧
    covY (fun w => U.1 (z₀ + w / (K : ℂ)), fun w => U.2.1 (z₀ + w / (K : ℂ)) / K, fun w => U.2.2 (z₀ + w / (K : ℂ)) / K) w =
      covY U (z₀ + w / (K : ℂ)) / (K : ℂ) := by
  have hKne : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK_pos.ne'
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
  constructor
  · have hl : HasDerivAt (fun t : ℝ => z₀ + (w + (t : ℂ)) / (K : ℂ)) ((K⁻¹ : ℝ) • (1 : ℂ)) 0 :=
      (((h0.const_add w).div_const (K : ℂ)).const_add z₀).congr_deriv (by rw [Complex.real_smul, Complex.ofReal_inv, mul_one, one_div])
    have hf : HasFDerivAt U.1 (fderiv ℝ U.1 (z₀ + w / (K : ℂ))) (z₀ + (w + ((0 : ℝ) : ℂ)) / (K : ℂ)) := by
      simpa only [Complex.ofReal_zero, add_zero] using (hU.differentiable smTop_ne_zero (z₀ + w / (K : ℂ))).hasFDerivAt
    have hd_W : deriv (fun t : ℝ => U.1 (z₀ + (w + (t : ℂ)) / (K : ℂ))) 0 =
        deriv (fun t : ℝ => U.1 (z₀ + w / (K : ℂ) + (t : ℂ))) 0 / (K : ℂ) := by
      have hc : HasDerivAt (fun t : ℝ => U.1 (z₀ + (w + (t : ℂ)) / (K : ℂ)))
          (fderiv ℝ U.1 (z₀ + w / (K : ℂ)) ((K⁻¹ : ℝ) • (1 : ℂ))) 0 := hf.comp_hasDerivAt 0 hl
      rw [hc.deriv, map_smul, ← deriv_x_eq_fderiv (hU.differentiable smTop_ne_zero _),
          Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul]
    dsimp [covX]; rw [hd_W, Complex.ofReal_div]; field_simp [hKne]
  · have hl : HasDerivAt (fun t : ℝ => z₀ + (w + Complex.I * (t : ℂ)) / (K : ℂ)) ((K⁻¹ : ℝ) • Complex.I) 0 :=
      ((((h0.const_mul Complex.I).const_add w).div_const (K : ℂ)).const_add z₀).congr_deriv (by
        rw [Complex.real_smul, Complex.ofReal_inv]; ring)
    have hf : HasFDerivAt U.1 (fderiv ℝ U.1 (z₀ + w / (K : ℂ))) (z₀ + (w + Complex.I * ((0 : ℝ) : ℂ)) / (K : ℂ)) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hU.differentiable smTop_ne_zero (z₀ + w / (K : ℂ))).hasFDerivAt
    have hd_W : deriv (fun t : ℝ => U.1 (z₀ + (w + Complex.I * (t : ℂ)) / (K : ℂ))) 0 =
        deriv (fun t : ℝ => U.1 (z₀ + w / (K : ℂ) + Complex.I * (t : ℂ))) 0 / (K : ℂ) := by
      have hc : HasDerivAt (fun t : ℝ => U.1 (z₀ + (w + Complex.I * (t : ℂ)) / (K : ℂ)))
          (fderiv ℝ U.1 (z₀ + w / (K : ℂ)) ((K⁻¹ : ℝ) • Complex.I)) 0 := hf.comp_hasDerivAt (0 : ℝ) hl
      rw [hc.deriv, map_smul, ← deriv_y_eq_fderiv (hU.differentiable smTop_ne_zero _),
          Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul]
    dsimp [covY]; rw [hd_W, Complex.ofReal_div]; field_simp [hKne]

private lemma mp2_int_weak_W {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} (hK_pos : 0 < K)
    {U : Field} (hm : hMin Ω K h U) {z₀ : ℂ} (hball_sub : Metric.closedBall z₀ (4 / K) ⊆ Ω)
    (V : ℂ → ℂ) (hV_cd : ContDiff ℝ smTop V) (_hV_cs : HasCompactSupport V)
    (hV_ts : tsupport V ⊆ Metric.ball (0 : ℂ) (39 / 10)) :
    ∫ w in Metric.ball (0 : ℂ) (39 / 10),
      ((covX (fun w => U.1 (z₀ + w / (K : ℂ)), fun w => U.2.1 (z₀ + w / (K : ℂ)) / K, fun w => U.2.2 (z₀ + w / (K : ℂ)) / K) w *
          starRingEnd ℂ (covX (V, fun w => U.2.1 (z₀ + w / (K : ℂ)) / K, fun w => U.2.2 (z₀ + w / (K : ℂ)) / K) w)).re +
       (covY (fun w => U.1 (z₀ + w / (K : ℂ)), fun w => U.2.1 (z₀ + w / (K : ℂ)) / K, fun w => U.2.2 (z₀ + w / (K : ℂ)) / K) w *
          starRingEnd ℂ (covY (V, fun w => U.2.1 (z₀ + w / (K : ℂ)) / K, fun w => U.2.2 (z₀ + w / (K : ℂ)) / K) w)).re -
       (1 / 2) * (1 - ‖U.1 (z₀ + w / (K : ℂ))‖ ^ 2) * (U.1 (z₀ + w / (K : ℂ)) * starRingEnd ℂ (V w)).re) = 0 := by
  let Ps : ℂ → ℂ := fun w => U.1 (z₀ + w / (K : ℂ))
  let A₁ : ℂ → ℝ := fun w => U.2.1 (z₀ + w / (K : ℂ)) / K
  let A₂ : ℂ → ℝ := fun w => U.2.2 (z₀ + w / (K : ℂ)) / K
  let W : Field := (Ps, A₁, A₂)
  change ∫ w in Metric.ball (0 : ℂ) (39 / 10),
      ((covX W w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
       (covY W w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
       (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re) = 0
  have hcovX_sc : ∀ w, covX W w = covX U (z₀ + w / (K : ℂ)) / (K : ℂ) :=
    fun w => (hcov_sc_helper hK_pos z₀ hm.1.1 w).1
  have hcovY_sc : ∀ w, covY W w = covY U (z₀ + w / (K : ℂ)) / (K : ℂ) :=
    fun w => (hcov_sc_helper hK_pos z₀ hm.1.1 w).2
  let Q : ℂ → ℂ := fun z => V ((K : ℂ) * (z - z₀))
  have hQ_cd : ContDiff ℝ smTop Q := hV_cd.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h0 := EL.first_var_P hΩ (hCoeffsOk Ω hK_pos h) hm.1 hm.2 hQ_cd
  let G_z : ℂ → ℝ := fun z =>
    (covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
    (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re -
    K ^ 2 / 2 * (1 - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re
  have hG_eq : ∫ z in Ω, G_z z = ∫ z : ℂ, G_z z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hnot : (K : ℂ) * (z - z₀) ∉ tsupport V := fun hm' => by
      have h1 : ‖(K : ℂ) * (z - z₀)‖ < 39 / 10 := by simpa [Metric.mem_ball] using hV_ts hm'
      rw [norm_mul, Complex.norm_of_nonneg hK_pos.le] at h1
      have h2 : ‖z - z₀‖ ≤ 4 / K := by rw [le_div_iff₀ hK_pos]; linarith only [h1]
      exact hz (hball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using h2))
    have hev : Q =ᶠ[𝓝 z] 0 := by
      have hv : V =ᶠ[𝓝 ((K : ℂ) * (z - z₀))] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hv.comp_tendsto ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto)
    have hQz : Q z = 0 := by by_contra hn; exact hnot (subset_tsupport V hn)
    have hcx0 : covX (Q, U.2.1, U.2.2) z = 0 := by
      have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hdx0 : deriv (fun t : ℝ => Q (z + (t : ℂ))) 0 = 0 :=
        (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev htx)).trans (deriv_const 0 0)
      dsimp [covX]; rw [hdx0, hQz]; simp
    have hcy0 : covY (Q, U.2.1, U.2.2) z = 0 := by
      have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hdy0 : deriv (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) 0 = 0 :=
        (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev hty)).trans (deriv_const 0 0)
      dsimp [covY]; rw [hdy0, hQz]; simp
    simp [G_z, hcx0, hcy0, hQz]
  have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume) G_z z₀
  have hsmul : ∫ y : ℂ, G_z (z₀ + y) = ∫ w : ℂ, (K⁻¹) ^ 2 * G_z (z₀ + w / (K : ℂ)) := by
    have h1 := MeasureTheory.Measure.integral_comp_smul volume (fun y : ℂ => G_z (z₀ + y)) (K⁻¹ : ℝ)
    simp only [Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_pos (pow_pos hK_pos 2), smul_eq_mul] at h1
    have hrew : (fun w : ℂ => G_z (z₀ + (K⁻¹ : ℝ) • w)) = fun w : ℂ => G_z (z₀ + w / (K : ℂ)) :=
      funext fun w => by congr 2; simp [Complex.real_smul, div_eq_inv_mul]
    rw [hrew] at h1
    have h2 := congrArg (fun t => (K⁻¹) ^ 2 * t) h1
    rw [← integral_const_mul, show (K⁻¹) ^ 2 * (K ^ 2 * ∫ y, G_z (z₀ + y)) = ∫ y, G_z (z₀ + y) by
      field_simp [hK_pos.ne']] at h2
    exact h2.symm
  have hpt_sc : ∀ w : ℂ, (K⁻¹) ^ 2 * G_z (z₀ + w / (K : ℂ)) =
      (covX W w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
      (covY W w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
      (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re := fun w => by
    have hVx : covX (V, A₁, A₂) w = covX (Q, U.2.1, U.2.2) (z₀ + w / (K : ℂ)) / (K : ℂ) := by
      have hl : HasDerivAt (fun t : ℝ => (K : ℂ) * (z₀ + w / (K : ℂ) + (t : ℂ) - z₀)) ((K : ℂ)) 0 := by
        have := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (z₀ + w / (K : ℂ))).sub_const z₀).const_mul (K : ℂ)
        exact this.congr_deriv (by simp)
      have harg : (K : ℂ) * (z₀ + w / (K : ℂ) + ((0 : ℝ) : ℂ) - z₀) = w := by
        simp only [Complex.ofReal_zero, add_zero]; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']; ring
      have hVf : HasFDerivAt V (fderiv ℝ V w) ((K : ℂ) * (z₀ + w / (K : ℂ) + ((0 : ℝ) : ℂ) - z₀)) := by
        rw [harg]; exact (hV_cd.differentiable smTop_ne_zero w).hasFDerivAt
      have hc : HasDerivAt (fun t : ℝ => V ((K : ℂ) * (z₀ + w / (K : ℂ) + (t : ℂ) - z₀))) (fderiv ℝ V w (K : ℂ)) 0 :=
        hVf.comp_hasDerivAt (0 : ℝ) hl
      have hd_Q : deriv (fun t : ℝ => Q (z₀ + w / (K : ℂ) + (t : ℂ))) 0 =
          (K : ℂ) * deriv (fun t : ℝ => V (w + (t : ℂ))) 0 := by
        change deriv (fun t : ℝ => V ((K : ℂ) * (z₀ + w / (K : ℂ) + (t : ℂ) - z₀))) 0 = _
        rw [hc.deriv, show (K : ℂ) = K • (1 : ℂ) by simp, map_smul,
            ← deriv_x_eq_fderiv (hV_cd.differentiable smTop_ne_zero w)]
        simp [Complex.real_smul]
      dsimp [covX, A₁]; rw [hd_Q]
      have hQw : Q (z₀ + w / (K : ℂ)) = V w := by
        dsimp [Q]; congr 1; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']; ring
      rw [hQw]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']
    have hVy : covY (V, A₁, A₂) w = covY (Q, U.2.1, U.2.2) (z₀ + w / (K : ℂ)) / (K : ℂ) := by
      have hl : HasDerivAt (fun t : ℝ => (K : ℂ) * (z₀ + w / (K : ℂ) + Complex.I * (t : ℂ) - z₀)) ((K : ℂ) * Complex.I) 0 := by
        have := ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add (z₀ + w / (K : ℂ))).sub_const z₀).const_mul (K : ℂ)
        exact this.congr_deriv (by simp)
      have harg : (K : ℂ) * (z₀ + w / (K : ℂ) + Complex.I * ((0 : ℝ) : ℂ) - z₀) = w := by
        simp only [Complex.ofReal_zero, mul_zero, add_zero]; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']; ring
      have hVf : HasFDerivAt V (fderiv ℝ V w) ((K : ℂ) * (z₀ + w / (K : ℂ) + Complex.I * ((0 : ℝ) : ℂ) - z₀)) := by
        rw [harg]; exact (hV_cd.differentiable smTop_ne_zero w).hasFDerivAt
      have hc : HasDerivAt (fun t : ℝ => V ((K : ℂ) * (z₀ + w / (K : ℂ) + Complex.I * (t : ℂ) - z₀))) (fderiv ℝ V w ((K : ℂ) * Complex.I)) 0 :=
        hVf.comp_hasDerivAt (0 : ℝ) hl
      have hd_Q : deriv (fun t : ℝ => Q (z₀ + w / (K : ℂ) + Complex.I * (t : ℂ))) 0 =
          (K : ℂ) * deriv (fun t : ℝ => V (w + Complex.I * (t : ℂ))) 0 := by
        change deriv (fun t : ℝ => V ((K : ℂ) * (z₀ + w / (K : ℂ) + Complex.I * (t : ℂ) - z₀))) 0 = _
        rw [hc.deriv, show (K : ℂ) * Complex.I = K • Complex.I by simp, map_smul,
            ← deriv_y_eq_fderiv (hV_cd.differentiable smTop_ne_zero w)]
        simp [Complex.real_smul]
      dsimp [covY, A₂]; rw [hd_Q]
      have hQw : Q (z₀ + w / (K : ℂ)) = V w := by
        dsimp [Q]; congr 1; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']; ring
      rw [hQw]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']
    have hQw : Q (z₀ + w / (K : ℂ)) = V w := by
      dsimp [Q]; congr 1; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']; ring
    rw [hcovX_sc w, hcovY_sc w, hVx, hVy]
    dsimp [G_z, Ps]; rw [hQw]
    simp only [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq]
    rw [show (K : ℂ) ^ 2 = ((K ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, Complex.div_ofReal_re]
    field_simp [hK_pos.ne']
  have h0' : ∫ z : ℂ, G_z z = 0 := by rw [← hG_eq]; simpa [G_z] using h0
  rw [← hshift, hsmul] at h0'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
    have hnot : w ∉ tsupport V := fun hm' => hw (hV_ts hm')
    have hev : V =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hVz : V w = 0 := by by_contra hn; exact hnot (subset_tsupport V hn)
    have hcx0 : covX (V, A₁, A₂) w = 0 := by
      have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hdx0 : deriv (fun t : ℝ => V (w + (t : ℂ))) 0 = 0 :=
        (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev htx)).trans (deriv_const 0 0)
      dsimp [covX]; rw [hdx0, hVz]; simp
    have hcy0 : covY (V, A₁, A₂) w = 0 := by
      have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hdy0 : deriv (fun t : ℝ => V (w + Complex.I * (t : ℂ))) 0 = 0 :=
        (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev hty)).trans (deriv_const 0 0)
      dsimp [covY]; rw [hdy0, hVz]; simp
    simp [hcx0, hcy0, hVz])]
  simpa only [hpt_sc] using h0'

private lemma mp2_int_h1 {M₀ : ℝ} {Ps : ℂ → ℂ} {A₁ A₂ : ℂ → ℝ}
    (_hM₀_pos : 0 < M₀)
    (hM₀ : ∀ w : ℂ,
      |dx (radCut 3 (7 / 2)) w| ≤ M₀ ∧ |dy (radCut 3 (7 / 2)) w| ≤ M₀ ∧
      |dx (dx (radCut 3 (7 / 2))) w| ≤ M₀ ∧ |dx (dy (radCut 3 (7 / 2))) w| ≤ M₀ ∧
      |dy (dy (radCut 3 (7 / 2))) w| ≤ M₀)
    (hPs_cd : ContDiff ℝ smTop Ps) (hA₁_cd : ContDiff ℝ smTop A₁) (hA₂_cd : ContDiff ℝ smTop A₂)
    (hPs_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 4, ‖Ps w‖ ≤ 1)
    (hweak_W : ∀ V : ℂ → ℂ, ContDiff ℝ smTop V → HasCompactSupport V →
      tsupport V ⊆ Metric.ball (0 : ℂ) (39 / 10) →
      ∫ w in Metric.ball (0 : ℂ) (39 / 10),
        ((covX (Ps, A₁, A₂) w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
         (covY (Ps, A₁, A₂) w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
         (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re) = 0) :
    ∫ w in Metric.closedBall (0 : ℂ) 3, (‖covX (Ps, A₁, A₂) w‖ ^ 2 + ‖covY (Ps, A₁, A₂) w‖ ^ 2) ≤
      Real.pi * (7 / 2) ^ 2 * (1 + 16 * M₀ ^ 2) := by
  let W : Field := (Ps, A₁, A₂)
  let vol35 : ℝ := Real.pi * (7 / 2) ^ 2
  let C₁ : ℝ := vol35 * (1 + 16 * M₀ ^ 2)
  change ∫ w in Metric.closedBall (0 : ℂ) 3, (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) ≤ C₁
  let η₀ : ℂ → ℝ := radCut 3 (7 / 2)
  have hη₀_cd : ContDiff ℝ smTop η₀ := contDiff_radCut 3 (7 / 2)
  have hη₀_cs : HasCompactSupport η₀ := hasCompactSupport_radCut (by norm_num) (by norm_num)
  have hη₀_ts : tsupport η₀ ⊆ Metric.ball (0 : ℂ) (39 / 10) :=
    (tsupport_radCut_subset (by norm_num) (by norm_num)).trans (Metric.closedBall_subset_ball (by norm_num))
  let V : ℂ → ℂ := fun w => ((η₀ w ^ 2 : ℝ) : ℂ) * Ps w
  have hV_cd : ContDiff ℝ smTop V := (Complex.ofRealCLM.contDiff.comp (hη₀_cd.pow 2)).mul hPs_cd
  have hV_cs : HasCompactSupport V := (hη₀_cs.comp_left (zero_pow (by norm_num))).comp_left Complex.ofReal_zero |>.mul_right
  have hV_ts : tsupport V ⊆ Metric.ball (0 : ℂ) (39 / 10) := by
    refine (closure_minimal ?_ (isClosed_tsupport η₀)).trans hη₀_ts
    intro w hw; exact subset_tsupport η₀ fun h => hw (by dsimp [V]; simp [h])
  have h0 := hweak_W V hV_cd hV_cs hV_ts
  have hpt : ∀ w ∈ Metric.ball (0 : ℂ) (39 / 10),
      η₀ w ^ 2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2 ≤
      ((covX W w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
       (covY W w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
       (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re) +
      (1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2) := by
    intro w hw
    have hPw : ‖Ps w‖ ≤ 1 := hPs_bd w (Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall hw))
    have hdx_V : covX (V, A₁, A₂) w = ((η₀ w ^ 2 : ℝ) : ℂ) * covX W w + ((2 * η₀ w * dx η₀ w : ℝ) : ℂ) * Ps w := by
      have h1r : DifferentiableAt ℝ (fun t : ℝ => η₀ (w + (t : ℂ)) ^ 2) 0 :=
        ((hη₀_cd.pow 2).comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
      have h1d : deriv (fun t : ℝ => η₀ (w + (t : ℂ)) ^ 2) 0 = 2 * η₀ w * dx η₀ w := by
        have hx : deriv (fun t : ℝ => η₀ (w + (t : ℂ)) ^ 2) 0 = ((2 : ℕ) : ℝ) * η₀ (w + ((0 : ℝ) : ℂ)) ^ (2 - 1) * fderiv ℝ η₀ w 1 :=
          ((hasDerivAt_x_comp (hη₀_cd.differentiable smTop_ne_zero w)).pow 2).deriv
        rw [hx, ← dx_eq_fderiv (hη₀_cd.differentiable smTop_ne_zero w)]
        simp only [Complex.ofReal_zero, add_zero, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl]; ring
      have h1c : DifferentiableAt ℝ (fun t : ℝ => ((η₀ (w + (t : ℂ)) ^ 2 : ℝ) : ℂ)) 0 :=
        Complex.ofRealCLM.differentiableAt.comp 0 h1r
      have h1cd : deriv (fun t : ℝ => ((η₀ (w + (t : ℂ)) ^ 2 : ℝ) : ℂ)) 0 = ((2 * η₀ w * dx η₀ w : ℝ) : ℂ) := by
        have := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1r.hasDerivAt).deriv
        exact this.trans (by simp [h1d])
      have h2c : DifferentiableAt ℝ (fun t : ℝ => Ps (w + (t : ℂ))) 0 :=
        (hPs_cd.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
      dsimp [covX, V]
      have hdm : deriv (fun t : ℝ => ((η₀ (w + (t : ℂ)) ^ 2 : ℝ) : ℂ) * Ps (w + (t : ℂ))) 0 =
          deriv (fun t : ℝ => ((η₀ (w + (t : ℂ)) ^ 2 : ℝ) : ℂ)) 0 * Ps (w + ((0 : ℝ) : ℂ)) +
          ((η₀ (w + ((0 : ℝ) : ℂ)) ^ 2 : ℝ) : ℂ) * deriv (fun t : ℝ => Ps (w + (t : ℂ))) 0 :=
        deriv_mul h1c h2c
      rw [hdm, h1cd]; simp only [Complex.ofReal_zero, add_zero]; ring
    have hdy_V : covY (V, A₁, A₂) w = ((η₀ w ^ 2 : ℝ) : ℂ) * covY W w + ((2 * η₀ w * dy η₀ w : ℝ) : ℂ) * Ps w := by
      have h1r : DifferentiableAt ℝ (fun t : ℝ => η₀ (w + Complex.I * (t : ℂ)) ^ 2) 0 :=
        ((hη₀_cd.pow 2).comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0
      have h1d : deriv (fun t : ℝ => η₀ (w + Complex.I * (t : ℂ)) ^ 2) 0 = 2 * η₀ w * dy η₀ w := by
        have hy : deriv (fun t : ℝ => η₀ (w + Complex.I * (t : ℂ)) ^ 2) 0 = ((2 : ℕ) : ℝ) * η₀ (w + Complex.I * ((0 : ℝ) : ℂ)) ^ (2 - 1) * fderiv ℝ η₀ w Complex.I :=
          ((hasDerivAt_y_comp (hη₀_cd.differentiable smTop_ne_zero w)).pow 2).deriv
        rw [hy, ← dy_eq_fderiv (hη₀_cd.differentiable smTop_ne_zero w)]
        simp only [Complex.ofReal_zero, mul_zero, add_zero, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl]; ring
      have h1c : DifferentiableAt ℝ (fun t : ℝ => ((η₀ (w + Complex.I * (t : ℂ)) ^ 2 : ℝ) : ℂ)) 0 :=
        Complex.ofRealCLM.differentiableAt.comp 0 h1r
      have h1cd : deriv (fun t : ℝ => ((η₀ (w + Complex.I * (t : ℂ)) ^ 2 : ℝ) : ℂ)) 0 = ((2 * η₀ w * dy η₀ w : ℝ) : ℂ) := by
        have := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1r.hasDerivAt).deriv
        exact this.trans (by simp [h1d])
      have h2c : DifferentiableAt ℝ (fun t : ℝ => Ps (w + Complex.I * (t : ℂ))) 0 :=
        (hPs_cd.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0
      dsimp [covY, V]
      have hdm : deriv (fun t : ℝ => ((η₀ (w + Complex.I * (t : ℂ)) ^ 2 : ℝ) : ℂ) * Ps (w + Complex.I * (t : ℂ))) 0 =
          deriv (fun t : ℝ => ((η₀ (w + Complex.I * (t : ℂ)) ^ 2 : ℝ) : ℂ)) 0 * Ps (w + Complex.I * ((0 : ℝ) : ℂ)) +
          ((η₀ (w + Complex.I * ((0 : ℝ) : ℂ)) ^ 2 : ℝ) : ℂ) * deriv (fun t : ℝ => Ps (w + Complex.I * (t : ℂ))) 0 :=
        deriv_mul h1c h2c
      rw [hdm, h1cd]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring
    have hrx : (covX W w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re =
        η₀ w ^ 2 * ‖covX W w‖ ^ 2 + 2 * η₀ w * dx η₀ w * (covX W w * starRingEnd ℂ (Ps w)).re := by
      rw [hdx_V, map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
    have hry : (covY W w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re =
        η₀ w ^ 2 * ‖covY W w‖ ^ 2 + 2 * η₀ w * dy η₀ w * (covY W w * starRingEnd ℂ (Ps w)).re := by
      rw [hdy_V, map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
    have hby : ∀ (c : ℂ) (d : ℝ), -2 * η₀ w * d * (c * starRingEnd ℂ (Ps w)).re ≤
        η₀ w ^ 2 * ‖c‖ ^ 2 / 2 + 2 * d ^ 2 := fun c d => by
      have hcs : |(c * starRingEnd ℂ (Ps w)).re| ≤ ‖c‖ :=
        (Complex.abs_re_le_norm _).trans <| by
          rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_right (norm_nonneg c) hPw
      have h1 : -2 * η₀ w * d * (c * starRingEnd ℂ (Ps w)).re ≤ 2 * |η₀ w| * |d| * ‖c‖ := by
        calc _ ≤ |-2 * η₀ w * d * (c * starRingEnd ℂ (Ps w)).re| := le_abs_self _
          _ = 2 * |η₀ w| * |d| * |(c * starRingEnd ℂ (Ps w)).re| := by rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
          _ ≤ 2 * |η₀ w| * |d| * ‖c‖ := mul_le_mul_of_nonneg_left hcs (by positivity)
      have hy : 2 * |η₀ w| * |d| * ‖c‖ ≤ (η₀ w * ‖c‖) ^ 2 / 2 + 2 * d ^ 2 := by
        have hsq := sq_nonneg (|η₀ w| * ‖c‖ - 2 * |d|)
        have he1 : (|η₀ w| * ‖c‖) ^ 2 = (η₀ w * ‖c‖) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
        have he2 : |d| ^ 2 = d ^ 2 := sq_abs d
        nlinarith only [hsq, he1, he2]
      nlinarith only [h1, hy]
    have hpot : (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re ≤ 1 / 2 := by
      have hrp : (Ps w * starRingEnd ℂ (V w)).re = η₀ w ^ 2 * ‖Ps w‖ ^ 2 := by
        dsimp [V]; rw [map_mul, Complex.conj_ofReal, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
      rw [hrp]
      have hη1 : η₀ w ^ 2 ≤ 1 := by have hm' := radCut_mem_Icc 3 (7 / 2) w; nlinarith only [hm'.1, hm'.2]
      have hp1 : 0 ≤ 1 - ‖Ps w‖ ^ 2 := by nlinarith only [hPw, norm_nonneg (Ps w)]
      have hp2 : ‖Ps w‖ ^ 2 ≤ 1 := by nlinarith only [hPw, norm_nonneg (Ps w)]
      have hηp : η₀ w ^ 2 * ‖Ps w‖ ^ 2 ≤ 1 := by nlinarith only [hη1, hp2, sq_nonneg (η₀ w), sq_nonneg ‖Ps w‖]
      nlinarith only [hp1, hp2, hηp, sq_nonneg (η₀ w), sq_nonneg ‖Ps w‖]
    have hx := hby (covX W w) (dx η₀ w)
    have hy := hby (covY W w) (dy η₀ w)
    linarith only [hrx, hry, hx, hy, hpot, sq_nonneg (dx η₀ w), sq_nonneg (dy η₀ w)]
  have hI_l : IntegrableOn (fun w => η₀ w ^ 2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2) (Metric.ball (0 : ℂ) (39 / 10)) :=
    (((hη₀_cd.continuous.pow 2).mul (((contDiff_covX ⟨hPs_cd, hA₁_cd, hA₂_cd⟩).continuous.norm.pow 2).add
      ((contDiff_covY ⟨hPs_cd, hA₁_cd, hA₂_cd⟩).continuous.norm.pow 2))).div_const 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) (39 / 10)) |>.mono_set Metric.ball_subset_closedBall
  have hI_w : IntegrableOn (fun w => (covX W w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
       (covY W w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
       (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re) (Metric.ball (0 : ℂ) (39 / 10)) :=
    ((((Complex.continuous_re.comp ((contDiff_covX ⟨hPs_cd, hA₁_cd, hA₂_cd⟩).continuous.mul
        (Complex.continuous_conj.comp (contDiff_covX ⟨hV_cd, hA₁_cd, hA₂_cd⟩).continuous))).add
      (Complex.continuous_re.comp ((contDiff_covY ⟨hPs_cd, hA₁_cd, hA₂_cd⟩).continuous.mul
        (Complex.continuous_conj.comp (contDiff_covY ⟨hV_cd, hA₁_cd, hA₂_cd⟩).continuous)))).sub
      (((continuous_const (y := (1 / 2 : ℝ))).mul ((continuous_const (y := (1 : ℝ))).sub (hPs_cd.continuous.norm.pow 2))).mul
        (Complex.continuous_re.comp (hPs_cd.continuous.mul (Complex.continuous_conj.comp hV_cd.continuous))))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) (39 / 10)) |>.mono_set Metric.ball_subset_closedBall)
  let rhs0 : ℂ → ℝ := fun w => if w ∈ Metric.closedBall (0 : ℂ) (7 / 2) then 1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2 else 0
  have hmono : ∫ w in Metric.ball (0 : ℂ) (39 / 10), η₀ w ^ 2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2 ≤
      ∫ w in Metric.closedBall (0 : ℂ) (7 / 2), (1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2) := by
    have hI_r : IntegrableOn rhs0 (Metric.ball (0 : ℂ) (39 / 10)) := by
      have hc : IntegrableOn (fun w => 1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2) (Metric.closedBall (0 : ℂ) (7 / 2)) :=
        ((((continuous_const (y := (1 / 2 : ℝ))).add ((continuous_const (y := (4 : ℝ))).mul ((contDiff_dx hη₀_cd).continuous.pow 2))).add
          ((continuous_const (y := (4 : ℝ))).mul ((contDiff_dy hη₀_cd).continuous.pow 2))).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : ℂ) (7 / 2)))
      exact ((integrable_indicator_iff measurableSet_closedBall).mpr hc).integrableOn.congr_fun
        (fun w _ => by dsimp [rhs0]; by_cases hm : w ∈ Metric.closedBall (0 : ℂ) (7 / 2) <;> simp [hm])
        measurableSet_ball
    have hpt' : ∀ w ∈ Metric.ball (0 : ℂ) (39 / 10),
        η₀ w ^ 2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2 ≤
        ((covX W w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
         (covY W w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
         (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re) + rhs0 w := fun w hw => by
      by_cases hm : w ∈ Metric.closedBall (0 : ℂ) (7 / 2)
      · dsimp [rhs0]; rw [ite_eq_left hm]; exact hpt w hw
      · dsimp [rhs0]; rw [ite_eq_right hm, add_zero]
        have hnot : w ∉ tsupport η₀ := fun h => hm (tsupport_radCut_subset (by norm_num) (by norm_num) h)
        have hev_η : η₀ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hη0 : η₀ w = 0 := by by_contra hn; exact hnot (subset_tsupport η₀ hn)
        have hev_V : V =ᶠ[𝓝 w] 0 := hev_η.mono fun y hy => by simp [V, hy]
        have hVz : V w = 0 := by simp [V, hη0]
        have hcx0 : covX (V, A₁, A₂) w = 0 := by
          have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
            have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
            simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
          have hdx0 : deriv (fun t : ℝ => V (w + (t : ℂ))) 0 = 0 :=
            (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_V htx)).trans (deriv_const 0 0)
          dsimp [covX]; rw [hdx0, hVz]; simp
        have hcy0 : covY (V, A₁, A₂) w = 0 := by
          have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
            have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
              (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
            simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
          have hdy0 : deriv (fun t : ℝ => V (w + Complex.I * (t : ℂ))) 0 = 0 :=
            (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_V hty)).trans (deriv_const 0 0)
          dsimp [covY]; rw [hdy0, hVz]; simp
        simp [hη0, hcx0, hcy0, hVz]
    have hr_eq : ∫ w in Metric.ball (0 : ℂ) (39 / 10), rhs0 w =
        ∫ w in Metric.closedBall (0 : ℂ) (7 / 2), (1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2) := by
      have hsub_cb : Metric.closedBall (0 : ℂ) (7 / 2) ⊆ Metric.ball (0 : ℂ) (39 / 10) :=
        Metric.closedBall_subset_ball (by norm_num)
      rw [show rhs0 = (Metric.closedBall (0 : ℂ) (7 / 2)).indicator (fun w => 1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2) from
            funext fun w => by dsimp [rhs0]; by_cases hm : w ∈ Metric.closedBall (0 : ℂ) (7 / 2) <;> simp [hm],
          setIntegral_indicator measurableSet_closedBall,
          Set.inter_eq_self_of_subset_right hsub_cb]
    have hsub : ∫ w in Metric.ball (0 : ℂ) (39 / 10), η₀ w ^ 2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2 ≤
        (∫ w in Metric.ball (0 : ℂ) (39 / 10),
          ((covX W w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
           (covY W w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
           (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re)) +
        ∫ w in Metric.ball (0 : ℂ) (39 / 10), rhs0 w := by
      rw [← integral_add hI_w hI_r]
      exact setIntegral_mono_on hI_l (hI_w.add hI_r) measurableSet_ball hpt'
    linarith only [hsub, hr_eq, h0]
  have hbd_rhs : ∫ w in Metric.closedBall (0 : ℂ) (7 / 2), (1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2) ≤ C₁ / 2 := by
    have hI_c : IntegrableOn (fun w : ℂ => 1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2) (Metric.closedBall (0 : ℂ) (7 / 2)) :=
      (((continuous_const (y := (1 / 2 : ℝ))).add ((continuous_const (y := (4 : ℝ))).mul ((contDiff_dx hη₀_cd).continuous.pow 2))).add
        ((continuous_const (y := (4 : ℝ))).mul ((contDiff_dy hη₀_cd).continuous.pow 2))).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) (7 / 2))
    have hm1 := setIntegral_mono_on hI_c
      (integrableOn_const (C := 1 / 2 + 4 * M₀ ^ 2 + 4 * M₀ ^ 2) (measure_closedBall_lt_top (x := (0 : ℂ)) (r := 7 / 2)).ne)
      measurableSet_closedBall fun w _ => by
        obtain ⟨h1', h2', _, _, _⟩ := hM₀ w
        have a : dx η₀ w ^ 2 ≤ M₀ ^ 2 := by nlinarith only [h1', abs_le.mp h1']
        have b : dy η₀ w ^ 2 ≤ M₀ ^ 2 := by nlinarith only [h2', abs_le.mp h2']
        linarith only [a, b]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at hm1
    change _ ≤ vol35 * (1 + 16 * M₀ ^ 2) / 2
    have hpi : (NNReal.pi : ℝ) = Real.pi := rfl
    rw [hpi] at hm1
    have : (7 / 2 : ℝ) ^ 2 * Real.pi * (1 / 2 + 4 * M₀ ^ 2 + 4 * M₀ ^ 2) = vol35 * (1 + 16 * M₀ ^ 2) / 2 := by
      dsimp [vol35]; ring
    change ∫ w in Metric.closedBall (0 : ℂ) (7 / 2), (1 / 2 + 4 * dx η₀ w ^ 2 + 4 * dy η₀ w ^ 2) ≤ (7 / 2) ^ 2 * Real.pi * (1 / 2 + 4 * M₀ ^ 2 + 4 * M₀ ^ 2) at hm1
    linarith only [hm1, this]
  have hlow : ∫ w in Metric.closedBall (0 : ℂ) 3, (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2 ≤
      ∫ w in Metric.ball (0 : ℂ) (39 / 10), η₀ w ^ 2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2 := by
    have h1 := setIntegral_mono_set hI_l (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 39 / 10)))
    have h2 : ∫ w in Metric.closedBall (0 : ℂ) 3, (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2 =
        ∫ w in Metric.closedBall (0 : ℂ) 3, η₀ w ^ 2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) / 2 :=
      setIntegral_congr_fun measurableSet_closedBall fun w hw => by
        dsimp [η₀]; rw [radCut_one_of_le (by norm_num) (by norm_num) (by simpa [Metric.mem_closedBall] using hw)]; ring
    linarith only [h1, h2]
  rw [integral_div] at hlow
  linarith only [hlow, hmono, hbd_rhs]

private lemma mp2_int_weak_g {Ps : ℂ → ℂ} {A₁ A₂ a b φ : ℂ → ℝ}
    (hPs_cd : ContDiff ℝ smTop Ps) (_hA₁_cd : ContDiff ℝ smTop A₁) (_hA₂_cd : ContDiff ℝ smTop A₂)
    (_ha_cd : ContDiff ℝ smTop a) (_hb_cd : ContDiff ℝ smTop b) (hφ_cd : ContDiff ℝ smTop φ)
    (hφ_grad : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), dx φ w = A₁ w - a w ∧ dy φ w = A₂ w - b w)
    (hweak_W : ∀ V : ℂ → ℂ, ContDiff ℝ smTop V → HasCompactSupport V →
      tsupport V ⊆ Metric.ball (0 : ℂ) (39 / 10) →
      ∫ w in Metric.ball (0 : ℂ) (39 / 10),
        ((covX (Ps, A₁, A₂) w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
         (covY (Ps, A₁, A₂) w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
         (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re) = 0) :
    let Pg : ℂ → ℂ := fun w => Ps w * Complex.exp (-Complex.I * (φ w : ℂ))
    let u : ℂ → ℝ := fun w => (Pg w).re
    let v : ℂ → ℝ := fun w => (Pg w).im
    ∀ V : ℂ → ℂ, ContDiff ℝ smTop V → HasCompactSupport V →
      tsupport V ⊆ Metric.ball (0 : ℂ) (5 / 2) →
      let P' : ℂ → ℂ := fun w => (u w : ℂ) + Complex.I * (v w : ℂ)
      let W' : Field := (P', a, b)
      let V' : Field := (V, a, b)
      ∫ w in Metric.ball (0 : ℂ) (5 / 2),
        ((covX W' w * starRingEnd ℂ (covX V' w)).re +
         (covY W' w * starRingEnd ℂ (covY V' w)).re -
         (1 / 2) * (1 - ‖P' w‖ ^ 2) * (P' w * starRingEnd ℂ (V w)).re) = 0 := by
  intro Pg u v V hV_cd hV_cs hV_ts P' W' V'
  have hPg_eq : ∀ w, (u w : ℂ) + Complex.I * (v w : ℂ) = Pg w := fun w => by
    apply Complex.ext <;> simp [u, v]
  have hexp_n : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := fun t => by
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hcov_gauge : ∀ (Q : ℂ → ℂ), ContDiff ℝ smTop Q → ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
      covX (fun z => Q z * Complex.exp (-Complex.I * (φ z : ℂ)), a, b) w =
        Complex.exp (-Complex.I * (φ w : ℂ)) * covX (Q, A₁, A₂) w ∧
      covY (fun z => Q z * Complex.exp (-Complex.I * (φ z : ℂ)), a, b) w =
        Complex.exp (-Complex.I * (φ w : ℂ)) * covY (Q, A₁, A₂) w := fun Q hQ w hw => by
    obtain ⟨hφx, hφy⟩ := hφ_grad w hw
    constructor
    · have hd1 : HasDerivAt (fun t : ℝ => Q (w + (t : ℂ))) (deriv (fun t : ℝ => Q (w + (t : ℂ))) 0) 0 :=
        ((hQ.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ (w + (t : ℂ)) : ℂ)))
          (Complex.exp (-Complex.I * (φ w : ℂ)) * (-Complex.I * (dx φ w : ℂ))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (φ (w + (t : ℂ)) : ℂ)) (-Complex.I * (dx φ w : ℂ)) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_x_comp (hφ_cd.differentiable smTop_ne_zero w)).congr_deriv
              (dx_eq_fderiv (hφ_cd.differentiable smTop_ne_zero w)).symm)).const_mul (-Complex.I)
        exact ((Complex.hasDerivAt_exp _).comp (0 : ℝ) hlin).congr_deriv (by simp only [Complex.ofReal_zero, add_zero])
      dsimp [covX]
      rw [show (fun t : ℝ => Q (w + (t : ℂ)) * Complex.exp (-Complex.I * (φ (w + (t : ℂ)) : ℂ))) =
            (fun t : ℝ => Q (w + (t : ℂ))) * (fun t : ℝ => Complex.exp (-Complex.I * (φ (w + (t : ℂ)) : ℂ))) from rfl,
          (hd1.mul hd2).deriv]
      simp only [Complex.ofReal_zero, add_zero]
      rw [hφx]; push_cast; ring
    · have hd1 : HasDerivAt (fun t : ℝ => Q (w + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => Q (w + Complex.I * (t : ℂ))) 0) 0 :=
        ((hQ.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ)))
          (Complex.exp (-Complex.I * (φ w : ℂ)) * (-Complex.I * (dy φ w : ℂ))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ)) (-Complex.I * (dy φ w : ℂ)) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_y_comp (hφ_cd.differentiable smTop_ne_zero w)).congr_deriv
              (dy_eq_fderiv (hφ_cd.differentiable smTop_ne_zero w)).symm)).const_mul (-Complex.I)
        exact ((Complex.hasDerivAt_exp _).comp (0 : ℝ) hlin).congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero])
      dsimp [covY]
      rw [show (fun t : ℝ => Q (w + Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ))) =
            (fun t : ℝ => Q (w + Complex.I * (t : ℂ))) * (fun t : ℝ => Complex.exp (-Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ))) from rfl,
          (hd1.mul hd2).deriv]
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      rw [hφy]; push_cast; ring
  let VW : ℂ → ℂ := fun w => V w * Complex.exp (Complex.I * (φ w : ℂ))
  have hVW_cd : ContDiff ℝ smTop VW :=
    hV_cd.mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ_cd)))
  have hVW_cs : HasCompactSupport VW := hV_cs.mul_right
  have hVW_ts : tsupport VW ⊆ Metric.ball (0 : ℂ) (39 / 10) :=
    (closure_minimal (fun w hw => subset_tsupport V (Function.mem_support.mpr fun h =>
      Function.mem_support.mp hw (by simp [VW, h]))) (isClosed_tsupport V)).trans
      (hV_ts.trans (Metric.ball_subset_ball (by norm_num)))
  have h0 := hweak_W VW hVW_cd hVW_cs hVW_ts
  have hpt_eq : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
      (covX W' w * starRingEnd ℂ (covX V' w)).re +
      (covY W' w * starRingEnd ℂ (covY V' w)).re -
      (1 / 2) * (1 - ‖P' w‖ ^ 2) * (P' w * starRingEnd ℂ (V w)).re =
      (covX (Ps, A₁, A₂) w * starRingEnd ℂ (covX (VW, A₁, A₂) w)).re +
      (covY (Ps, A₁, A₂) w * starRingEnd ℂ (covY (VW, A₁, A₂) w)).re -
      (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (VW w)).re := fun w hw => by
    have hP'_eq : P' = Pg := funext hPg_eq
    have hV_id : (fun z => VW z * Complex.exp (-Complex.I * (φ z : ℂ))) = V := funext fun z => by
      dsimp [VW]; rw [mul_assoc, ← Complex.exp_add]; simp
    obtain ⟨hcxP, hcyP⟩ := hcov_gauge Ps hPs_cd w hw
    obtain ⟨hcxV, hcyV⟩ := hcov_gauge VW hVW_cd w hw
    rw [hV_id] at hcxV hcyV
    have he_unit : Complex.exp (-Complex.I * (φ w : ℂ)) * starRingEnd ℂ (Complex.exp (-Complex.I * (φ w : ℂ))) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hexp_n]; norm_num
    have he_conj : starRingEnd ℂ (Complex.exp (Complex.I * (φ w : ℂ))) = Complex.exp (-Complex.I * (φ w : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp
    change (covX (P', a, b) w * starRingEnd ℂ (covX (V, a, b) w)).re +
      (covY (P', a, b) w * starRingEnd ℂ (covY (V, a, b) w)).re -
      (1 / 2) * (1 - ‖P' w‖ ^ 2) * (P' w * starRingEnd ℂ (V w)).re = _
    rw [hP'_eq, show covX (Pg, a, b) w = _ from hcxP, show covY (Pg, a, b) w = _ from hcyP, hcxV, hcyV]
    dsimp [Pg, VW]
    rw [map_mul, map_mul, map_mul, he_conj, norm_mul, hexp_n, mul_one]
    have hx_e : (Complex.exp (-Complex.I * (φ w : ℂ)) * covX (Ps, A₁, A₂) w) *
        (starRingEnd ℂ (Complex.exp (-Complex.I * (φ w : ℂ))) * starRingEnd ℂ (covX (VW, A₁, A₂) w)) =
        covX (Ps, A₁, A₂) w * starRingEnd ℂ (covX (VW, A₁, A₂) w) := by
      calc _ = (Complex.exp (-Complex.I * (φ w : ℂ)) * starRingEnd ℂ (Complex.exp (-Complex.I * (φ w : ℂ)))) *
            (covX (Ps, A₁, A₂) w * starRingEnd ℂ (covX (VW, A₁, A₂) w)) := by ring
        _ = _ := by rw [he_unit, one_mul]
    have hy_e : (Complex.exp (-Complex.I * (φ w : ℂ)) * covY (Ps, A₁, A₂) w) *
        (starRingEnd ℂ (Complex.exp (-Complex.I * (φ w : ℂ))) * starRingEnd ℂ (covY (VW, A₁, A₂) w)) =
        covY (Ps, A₁, A₂) w * starRingEnd ℂ (covY (VW, A₁, A₂) w) := by
      calc _ = (Complex.exp (-Complex.I * (φ w : ℂ)) * starRingEnd ℂ (Complex.exp (-Complex.I * (φ w : ℂ)))) *
            (covY (Ps, A₁, A₂) w * starRingEnd ℂ (covY (VW, A₁, A₂) w)) := by ring
        _ = _ := by rw [he_unit, one_mul]
    have hp_e : (Ps w * Complex.exp (-Complex.I * (φ w : ℂ))) * starRingEnd ℂ (V w) =
        Ps w * (starRingEnd ℂ (V w) * Complex.exp (-Complex.I * (φ w : ℂ))) := by ring
    rw [hx_e, hy_e, hp_e]
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpt_eq, ← h0]
  exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Metric.isOpen_ball.measurableSet.nullMeasurableSet
    (Metric.ball_subset_ball (by norm_num : (5 / 2 : ℝ) ≤ 39 / 10)) (Filter.Eventually.of_forall fun w hw => by
      have hnot : w ∉ tsupport V := fun h => hw.2 (hV_ts h)
      have hev : VW =ᶠ[𝓝 w] 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun z hz => by simp [VW, hz]
      have hVWz : VW w = 0 := by by_contra hn; exact hnot (subset_tsupport V fun h => hn (by simp [VW, h]))
      have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      have hcx0 : covX (VW, A₁, A₂) w = 0 := by
        dsimp [covX]
        rw [show deriv (fun t : ℝ => VW (w + (t : ℂ))) 0 = 0 from
          ((Filter.EventuallyEq.comp_tendsto hev htx).deriv_eq).trans (deriv_const 0 0)]
        simp [hVWz]
      have hcy0 : covY (VW, A₁, A₂) w = 0 := by
        dsimp [covY]
        rw [show deriv (fun t : ℝ => VW (w + Complex.I * (t : ℂ))) 0 = 0 from
          ((Filter.EventuallyEq.comp_tendsto hev hty).deriv_eq).trans (deriv_const 0 0)]
        simp [hVWz]
      simp [hcx0, hcy0, hVWz])).symm

private lemma mp2_int_coulomb {C₀ C₁ C_boot : ℝ} (hC₀ : 0 < C₀)
    {Ps : ℂ → ℂ} {A₁ A₂ : ℂ → ℝ}
    (hPs_cd : ContDiff ℝ smTop Ps) (hA₁_cd : ContDiff ℝ smTop A₁) (hA₂_cd : ContDiff ℝ smTop A₂)
    (hPs_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 4, ‖Ps w‖ ≤ 1)
    (hBs_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 4, 0 ≤ B (Ps, A₁, A₂) w ∧ B (Ps, A₁, A₂) w ≤ 2 * C₀)
    (hBs_grad_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 4,
      dx (B (Ps, A₁, A₂)) w ^ 2 + dy (B (Ps, A₁, A₂)) w ^ 2 ≤ ‖covX (Ps, A₁, A₂) w‖ ^ 2 + ‖covY (Ps, A₁, A₂) w‖ ^ 2)
    (hweak_W : ∀ V : ℂ → ℂ, ContDiff ℝ smTop V → HasCompactSupport V →
      tsupport V ⊆ Metric.ball (0 : ℂ) (39 / 10) →
      ∫ w in Metric.ball (0 : ℂ) (39 / 10),
        ((covX (Ps, A₁, A₂) w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
         (covY (Ps, A₁, A₂) w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
         (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re) = 0)
    (hH1_W : ∫ w in Metric.closedBall (0 : ℂ) 3, (‖covX (Ps, A₁, A₂) w‖ ^ 2 + ‖covY (Ps, A₁, A₂) w‖ ^ 2) ≤ C₁)
    (hboot : ∀ {u v a b : ℂ → ℝ},
      ContDiff ℝ smTop u → ContDiff ℝ smTop v → ContDiff ℝ smTop a → ContDiff ℝ smTop b →
      (∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), u w ^ 2 + v w ^ 2 ≤ 1) →
      (∀ w ∈ Metric.closedBall (0 : ℂ) (24 / 10), |a w| ≤ 12 * C₀ ∧ |b w| ≤ 12 * C₀) →
      (∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), dx a w + dy b w = 0) →
      (∀ w ∈ Metric.closedBall (0 : ℂ) (22 / 10), |dx b w - dy a w| ≤ 2 * C₀) →
      (∫ w in Metric.closedBall (0 : ℂ) (20 / 10),
        (dx (fun z => dx b z - dy a z) w ^ 2 + dy (fun z => dx b z - dy a z) w ^ 2) ≤ C₁) →
      (∫ w in Metric.closedBall (0 : ℂ) (24 / 10),
        (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) ≤ 2 * C₁ + 4 * (12 * C₀) ^ 2 * (Real.pi * (24 / 10) ^ 2)) →
      (∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
        dx (dx u) w + dy (dy u) w =
          -2 * (a w * dx v w + b w * dy v w) + (a w ^ 2 + b w ^ 2) * u w -
          (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * u w ∧
        dx (dx v) w + dy (dy v) w =
          2 * (a w * dx u w + b w * dy u w) + (a w ^ 2 + b w ^ 2) * v w -
          (1 / 2) * (1 - u w ^ 2 - v w ^ 2) * v w) →
      dx u 0 ^ 2 + dy u 0 ^ 2 + dx v 0 ^ 2 + dy v 0 ^ 2 ≤ C_boot) :
    ‖covX (Ps, A₁, A₂) 0‖ ^ 2 + ‖covY (Ps, A₁, A₂) 0‖ ^ 2 ≤ 2 * C_boot + 4 * (12 * C₀) ^ 2 := by
  let W : Field := (Ps, A₁, A₂)
  let Bs : ℂ → ℝ := B W
  let A_max : ℝ := 12 * C₀
  let M_B : ℝ := 2 * C₀
  let C₂ : ℝ := 2 * C₁ + 4 * A_max ^ 2 * (Real.pi * (24 / 10) ^ 2)
  let χ : ℂ → ℝ := radCut (5 / 2) 3
  have hχ_cd : ContDiff ℝ smTop χ := contDiff_radCut (5 / 2) 3
  let ω : ℂ → ℝ := fun w => χ w * Bs w
  have hω_cd : ContDiff ℝ smTop ω := hχ_cd.mul (contDiff_B ⟨hPs_cd, hA₁_cd, hA₂_cd⟩)
  have hω_cs : HasCompactSupport ω :=
    (hasCompactSupport_radCut (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num : (5 / 2 : ℝ) < 3)).mul_right
  have hω_supp : ∀ z, z ∉ Metric.closedBall (0 : ℂ) 3 → ω z = 0 := fun z hz => by
    have hge : (3 : ℝ) ≤ ‖z‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hz)).le
    simp [ω, χ, radCut_zero_of_ge (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num : (5 / 2 : ℝ) < 3) hge]
  have hω_bdd : ∀ z, |ω z| ≤ M_B := fun z => by
    by_cases hm' : z ∈ Metric.closedBall (0 : ℂ) 3
    · have hχm := radCut_mem_Icc (5 / 2) 3 z
      have hbm := hBs_bd z (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4) hm')
      dsimp [ω, M_B]; rw [abs_mul, abs_of_nonneg hχm.1, abs_of_nonneg hbm.1]
      exact (mul_le_of_le_one_left hbm.1 hχm.2).trans hbm.2
    · rw [hω_supp z hm', abs_zero]; dsimp [M_B]; positivity
  let a : ℂ → ℝ := bsA1 ω
  let b : ℂ → ℝ := bsA2 ω
  have ha_cd : ContDiff ℝ smTop a := contDiff_bsA1 hω_cd hω_cs
  have hb_cd : ContDiff ℝ smTop b := contDiff_bsA2 hω_cd hω_cs
  have hAb3 : ∀ w ∈ Metric.closedBall (0 : ℂ) 3, |a w| ≤ A_max ∧ |b w| ≤ A_max := fun w hw => by
    have h0 := bsA_norm_bound hω_cd.continuous (z₀ := 0) (R := 3) (M := M_B) (by norm_num) (by dsimp [M_B]; positivity) hω_supp hω_bdd w hw
    exact ⟨h0.1.trans_eq (by dsimp [A_max, M_B]; ring), h0.2.trans_eq (by dsimp [A_max, M_B]; ring)⟩
  have hdiv_ab : ∀ w, dx a w + dy b w = 0 := bsA_div_zero hω_cd hω_cs
  have hcurl_ab : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), dx b w - dy a w = Bs w := fun w hw => by
    have hc := bsA_curl_eq hω_cd hω_cs w
    have h1 : ω w = Bs w := by
      dsimp [ω, χ]
      rw [radCut_one_of_le (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num : (5 / 2 : ℝ) < 3)
        (by simpa [Metric.mem_ball] using hw : ‖w‖ < 5 / 2).le, one_mul]
    rw [h1] at hc; exact hc
  have hcurl_diff : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
      dx (fun z => A₂ z - b z) w = dy (fun z => A₁ z - a z) w := fun w hw => by
    rw [dx_sub' (hA₂_cd.differentiable smTop_ne_zero) (hb_cd.differentiable smTop_ne_zero) w,
        dy_sub' (hA₁_cd.differentiable smTop_ne_zero) (ha_cd.differentiable smTop_ne_zero) w]
    have hc := hcurl_ab w hw; dsimp [Bs, B, W] at hc; linarith only [hc]
  obtain ⟨φ, hφ_cd, hφ_grad⟩ := poincare_ball (hA₁_cd.sub ha_cd) (hA₂_cd.sub hb_cd) (by norm_num : (0 : ℝ) < 5 / 2) hcurl_diff
  let Pg : ℂ → ℂ := fun w => Ps w * Complex.exp (-Complex.I * (φ w : ℂ))
  have hPg_cd : ContDiff ℝ smTop Pg :=
    hPs_cd.mul (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ_cd)))
  let u : ℂ → ℝ := fun w => (Pg w).re
  let v : ℂ → ℝ := fun w => (Pg w).im
  have hu_cd : ContDiff ℝ smTop u := Complex.reCLM.contDiff.comp hPg_cd
  have hv_cd : ContDiff ℝ smTop v := Complex.imCLM.contDiff.comp hPg_cd
  have hPg_eq : ∀ w, (u w : ℂ) + Complex.I * (v w : ℂ) = Pg w := fun w => by apply Complex.ext <;> simp [u, v]
  have hexp_n : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := fun t => by
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnorm_uv : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2), u w ^ 2 + v w ^ 2 ≤ 1 := fun w hw => by
    have h1 : u w ^ 2 + v w ^ 2 = ‖Pg w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [u, v, sq]
    rw [h1]; dsimp [Pg]; rw [norm_mul, hexp_n, mul_one]
    have hp := hPs_bd w (Metric.closedBall_subset_closedBall (by norm_num : (5 / 2 : ℝ) ≤ 4) (Metric.ball_subset_closedBall hw))
    nlinarith only [hp, norm_nonneg (Ps w)]
  have hcov_gauge : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
      covX (Pg, a, b) w = Complex.exp (-Complex.I * (φ w : ℂ)) * covX W w ∧
      covY (Pg, a, b) w = Complex.exp (-Complex.I * (φ w : ℂ)) * covY W w := fun w hw => by
    obtain ⟨hφx, hφy⟩ := hφ_grad w hw
    constructor
    · have hd1 : HasDerivAt (fun t : ℝ => Ps (w + (t : ℂ))) (deriv (fun t : ℝ => Ps (w + (t : ℂ))) 0) 0 :=
        ((hPs_cd.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero (0 : ℝ)).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ (w + (t : ℂ)) : ℂ)))
          (Complex.exp (-Complex.I * (φ w : ℂ)) * (-Complex.I * (dx φ w : ℂ))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (φ (w + (t : ℂ)) : ℂ)) (-Complex.I * (dx φ w : ℂ)) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_x_comp (hφ_cd.differentiable smTop_ne_zero w)).congr_deriv
              (dx_eq_fderiv (hφ_cd.differentiable smTop_ne_zero w)).symm)).const_mul (-Complex.I)
        exact ((Complex.hasDerivAt_exp _).comp (0 : ℝ) hlin).congr_deriv (by simp only [Complex.ofReal_zero, add_zero])
      dsimp [covX, Pg, W]
      rw [show (fun t : ℝ => Ps (w + (t : ℂ)) * Complex.exp (-Complex.I * (φ (w + (t : ℂ)) : ℂ))) =
            (fun t : ℝ => Ps (w + (t : ℂ))) * (fun t : ℝ => Complex.exp (-Complex.I * (φ (w + (t : ℂ)) : ℂ))) from rfl,
          (hd1.mul hd2).deriv]
      simp only [Complex.ofReal_zero, add_zero]; rw [hφx]; push_cast; ring
    · have hd1 : HasDerivAt (fun t : ℝ => Ps (w + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => Ps (w + Complex.I * (t : ℂ))) 0) 0 :=
        ((hPs_cd.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero (0 : ℝ)).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ)))
          (Complex.exp (-Complex.I * (φ w : ℂ)) * (-Complex.I * (dy φ w : ℂ))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ)) (-Complex.I * (dy φ w : ℂ)) 0 :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_y_comp (hφ_cd.differentiable smTop_ne_zero w)).congr_deriv
              (dy_eq_fderiv (hφ_cd.differentiable smTop_ne_zero w)).symm)).const_mul (-Complex.I)
        exact ((Complex.hasDerivAt_exp _).comp (0 : ℝ) hlin).congr_deriv (by simp only [Complex.ofReal_zero, mul_zero, add_zero])
      dsimp [covY, Pg, W]
      rw [show (fun t : ℝ => Ps (w + Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ))) =
            (fun t : ℝ => Ps (w + Complex.I * (t : ℂ))) * (fun t : ℝ => Complex.exp (-Complex.I * (φ (w + Complex.I * (t : ℂ)) : ℂ))) from rfl,
          (hd1.mul hd2).deriv]
      simp only [Complex.ofReal_zero, mul_zero, add_zero]; rw [hφy]; push_cast; ring
  have hweak_g := mp2_int_weak_g hPs_cd hA₁_cd hA₂_cd ha_cd hb_cd hφ_cd hφ_grad hweak_W
  have hpde := gl_pde_of_weak_coulomb (by norm_num : (0 : ℝ) < 5 / 2) hu_cd hv_cd ha_cd hb_cd
    (fun w _ => hdiv_ab w) hweak_g
  have hBbd : ∀ w ∈ Metric.closedBall (0 : ℂ) (22 / 10), |dx b w - dy a w| ≤ M_B := fun w hw => by
    rw [hcurl_ab w (Metric.closedBall_subset_ball (by norm_num) hw)]
    have hb := hBs_bd w (Metric.closedBall_subset_closedBall (by norm_num) hw)
    rw [abs_of_nonneg hb.1]; exact hb.2
  have hBgrad : ∫ w in Metric.closedBall (0 : ℂ) (20 / 10),
      (dx (fun z => dx b z - dy a z) w ^ 2 + dy (fun z => dx b z - dy a z) w ^ 2) ≤ C₁ := by
    have heq : ∀ w ∈ Metric.closedBall (0 : ℂ) (20 / 10),
        dx (fun z => dx b z - dy a z) w ^ 2 + dy (fun z => dx b z - dy a z) w ^ 2 =
        dx Bs w ^ 2 + dy Bs w ^ 2 := fun w hw => by
      have hev : (fun z => dx b z - dy a z) =ᶠ[𝓝 w] Bs :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by norm_num) hw)) hcurl_ab
      have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      rw [show dx (fun z => dx b z - dy a z) w = dx Bs w from Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev htx),
          show dy (fun z => dx b z - dy a z) w = dy Bs w from Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev hty)]
    rw [setIntegral_congr_fun measurableSet_closedBall heq]
    have hI_W : IntegrableOn (fun w => ‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) (Metric.closedBall (0 : ℂ) 3) :=
      (((contDiff_covX ⟨hPs_cd, hA₁_cd, hA₂_cd⟩).continuous.norm.pow 2).add
       ((contDiff_covY ⟨hPs_cd, hA₁_cd, hA₂_cd⟩).continuous.norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 3)
    have hI_B : IntegrableOn (fun w => dx Bs w ^ 2 + dy Bs w ^ 2) (Metric.closedBall (0 : ℂ) (20 / 10)) :=
      (((contDiff_dx (contDiff_B ⟨hPs_cd, hA₁_cd, hA₂_cd⟩)).continuous.pow 2).add
       ((contDiff_dy (contDiff_B ⟨hPs_cd, hA₁_cd, hA₂_cd⟩)).continuous.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (20 / 10))
    exact (setIntegral_mono_on hI_B (hI_W.mono_set (Metric.closedBall_subset_closedBall (by norm_num)))
      measurableSet_closedBall fun w hw => hBs_grad_bd w (Metric.closedBall_subset_closedBall (by norm_num) hw)).trans
      ((setIntegral_mono_set hI_W (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall (by norm_num)))).trans hH1_W)
  have hrel_pt : ∀ w ∈ Metric.ball (0 : ℂ) (5 / 2),
      (dx u w + a w * v w) ^ 2 + (dx v w - a w * u w) ^ 2 = ‖covX W w‖ ^ 2 ∧
      (dy u w + b w * v w) ^ 2 + (dy v w - b w * u w) ^ 2 = ‖covY W w‖ ^ 2 := fun w hwb => by
    obtain ⟨hcx, hcy⟩ := hcov_gauge w hwb
    have hdx_Pg : deriv (fun t : ℝ => Pg (w + (t : ℂ))) 0 = (dx u w : ℂ) + Complex.I * (dx v w : ℂ) := by
      have h1 : HasDerivAt (fun t : ℝ => (u (w + (t : ℂ)) : ℂ)) (dx u w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_x_comp (hu_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hu_cd.differentiable smTop_ne_zero w)).symm)
      have h2 : HasDerivAt (fun t : ℝ => (v (w + (t : ℂ)) : ℂ)) (dx v w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_x_comp (hv_cd.differentiable smTop_ne_zero w)).congr_deriv (dx_eq_fderiv (hv_cd.differentiable smTop_ne_zero w)).symm)
      have heq : (fun t : ℝ => Pg (w + (t : ℂ))) = fun t : ℝ => (u (w + (t : ℂ)) : ℂ) + Complex.I * (v (w + (t : ℂ)) : ℂ) :=
        funext fun t => (hPg_eq _).symm
      rw [heq]; exact (h1.add (h2.const_mul Complex.I)).deriv
    have hdy_Pg : deriv (fun t : ℝ => Pg (w + Complex.I * (t : ℂ))) 0 = (dy u w : ℂ) + Complex.I * (dy v w : ℂ) := by
      have h1 : HasDerivAt (fun t : ℝ => (u (w + Complex.I * (t : ℂ)) : ℂ)) (dy u w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_y_comp (hu_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hu_cd.differentiable smTop_ne_zero w)).symm)
      have h2 : HasDerivAt (fun t : ℝ => (v (w + Complex.I * (t : ℂ)) : ℂ)) (dy v w : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_y_comp (hv_cd.differentiable smTop_ne_zero w)).congr_deriv (dy_eq_fderiv (hv_cd.differentiable smTop_ne_zero w)).symm)
      have heq : (fun t : ℝ => Pg (w + Complex.I * (t : ℂ))) = fun t : ℝ => (u (w + Complex.I * (t : ℂ)) : ℂ) + Complex.I * (v (w + Complex.I * (t : ℂ)) : ℂ) :=
        funext fun t => (hPg_eq _).symm
      rw [heq]; exact (h1.add (h2.const_mul Complex.I)).deriv
    constructor
    · have h1 : ‖covX (Pg, a, b) w‖ ^ 2 = ‖covX W w‖ ^ 2 := by rw [hcx, norm_mul, hexp_n, one_mul]
      rw [← h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [covX]; rw [hdx_Pg, ← hPg_eq w]
      simp only [Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    · have h1 : ‖covY (Pg, a, b) w‖ ^ 2 = ‖covY W w‖ ^ 2 := by rw [hcy, norm_mul, hexp_n, one_mul]
      rw [← h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [covY]; rw [hdy_Pg, ← hPg_eq w]
      simp only [Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hgradU : ∫ w in Metric.closedBall (0 : ℂ) (24 / 10),
      (dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) ≤ C₂ := by
    have hpt : ∀ w ∈ Metric.closedBall (0 : ℂ) (24 / 10),
        dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2 ≤
        2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) + 4 * A_max ^ 2 := fun w hw => by
      have hwb : w ∈ Metric.ball (0 : ℂ) (5 / 2) := Metric.closedBall_subset_ball (by norm_num) hw
      obtain ⟨hnx, hny⟩ := hrel_pt w hwb
      obtain ⟨ha', hb'⟩ := hAb3 w (Metric.closedBall_subset_closedBall (by norm_num) hw)
      have ha2 : a w ^ 2 ≤ A_max ^ 2 := by nlinarith only [ha', abs_le.mp ha']
      have hb2 : b w ^ 2 ≤ A_max ^ 2 := by nlinarith only [hb', abs_le.mp hb']
      have huv := hnorm_uv w hwb
      nlinarith only [hnx, hny, ha2, hb2, huv,
        sq_nonneg (dx u w + 2 * a w * v w), sq_nonneg (dx v w - 2 * a w * u w),
        sq_nonneg (dy u w + 2 * b w * v w), sq_nonneg (dy v w - 2 * b w * u w),
        sq_nonneg (u w), sq_nonneg (v w)]
    have hI_l : IntegrableOn (fun w => dx u w ^ 2 + dy u w ^ 2 + dx v w ^ 2 + dy v w ^ 2) (Metric.closedBall (0 : ℂ) (24 / 10)) :=
      (((((contDiff_dx hu_cd).continuous.pow 2).add ((contDiff_dy hu_cd).continuous.pow 2)).add
        ((contDiff_dx hv_cd).continuous.pow 2)).add ((contDiff_dy hv_cd).continuous.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (24 / 10))
    have hI_W3 : IntegrableOn (fun w => ‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) (Metric.closedBall (0 : ℂ) 3) :=
      (((contDiff_covX ⟨hPs_cd, hA₁_cd, hA₂_cd⟩).continuous.norm.pow 2).add
       ((contDiff_covY ⟨hPs_cd, hA₁_cd, hA₂_cd⟩).continuous.norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 3)
    have hI_W24 : IntegrableOn (fun w => ‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) (Metric.closedBall (0 : ℂ) (24 / 10)) :=
      hI_W3.mono_set (Metric.closedBall_subset_closedBall (by norm_num))
    have hI_c : IntegrableOn (fun _ : ℂ => 4 * A_max ^ 2) (Metric.closedBall (0 : ℂ) (24 / 10)) :=
      integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := 24 / 10)).ne
    have hm1 := setIntegral_mono_on hI_l ((hI_W24.const_mul 2).add hI_c) measurableSet_closedBall hpt
    dsimp only [Pi.add_apply] at hm1
    rw [integral_add (f := fun w => 2 * (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2)) (g := fun _ => 4 * A_max ^ 2) (hI_W24.const_mul 2) hI_c,
        integral_const_mul, setIntegral_const, smul_eq_mul,
        Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 24 / 10), ENNReal.coe_toReal] at hm1
    have hW_le := (setIntegral_mono_set hI_W3 (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall (by norm_num : (24 / 10 : ℝ) ≤ 3)))).trans hH1_W
    have hv_eq : ((24 / 10 : ℝ) ^ 2 * (NNReal.pi : ℝ)) * (4 * A_max ^ 2) = 4 * A_max ^ 2 * (Real.pi * (24 / 10) ^ 2) := by
      change ((24 / 10 : ℝ) ^ 2 * Real.pi) * (4 * A_max ^ 2) = _; ring
    dsimp [C₂]; linarith only [hm1, hW_le, hv_eq]
  have h0_bd := hboot hu_cd hv_cd ha_cd hb_cd hnorm_uv
    (fun w hw => hAb3 w (Metric.closedBall_subset_closedBall (by norm_num) hw))
    (fun w _ => hdiv_ab w) hBbd hBgrad hgradU hpde
  have h0m : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (5 / 2) := Metric.mem_ball_self (by norm_num)
  obtain ⟨hnx, hny⟩ := hrel_pt 0 h0m
  obtain ⟨ha0, hb0⟩ := hAb3 0 (Metric.mem_closedBall_self (by norm_num))
  have ha2 : a 0 ^ 2 ≤ A_max ^ 2 := by nlinarith only [ha0, abs_le.mp ha0]
  have hb2 : b 0 ^ 2 ≤ A_max ^ 2 := by nlinarith only [hb0, abs_le.mp hb0]
  have huv0 := hnorm_uv 0 h0m
  nlinarith only [hnx, hny, ha2, hb2, huv0, h0_bd,
    sq_nonneg (dx u 0 - a 0 * v 0), sq_nonneg (dx v 0 + a 0 * u 0),
    sq_nonneg (dy u 0 - b 0 * v 0), sq_nonneg (dy v 0 + b 0 * u 0),
    sq_nonneg (u 0), sq_nonneg (v 0)]

/-- Interior pure-`L²` gradient bound: `‖D_A P(z₀)‖ ≤ C_g K` whenever `closedBall z₀ (4/K) ⊆ Ω`
    and `h ≤ C₀ K²` (`K ≥ 1`). -/
lemma mp2_interior_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ {K h : ℝ}, 1 ≤ K → 0 < h → h ≤ C₀ * K ^ 2 →
      ∀ {U : Field}, hMin Ω K h U →
      ∀ z₀ ∈ closure Ω, Metric.closedBall z₀ (4 / K) ⊆ Ω →
        ‖covX U z₀‖ ^ 2 + ‖covY U z₀‖ ^ 2 ≤ (C_g * K) ^ 2 := by
  -- Universal constants from cutoffs, local H², div-curl, Ladyzhenskaya, Sobolev.
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_radCut_bounds (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 7 / 2)
  let vol35 : ℝ := Real.pi * (7 / 2) ^ 2
  let C₁ : ℝ := vol35 * (1 + 16 * M₀ ^ 2)
  let A_max : ℝ := 12 * C₀
  let M_B : ℝ := 2 * C₀
  let C₂ : ℝ := 2 * C₁ + 4 * A_max ^ 2 * (Real.pi * (24 / 10) ^ 2)
  obtain ⟨C_boot, hCb_pos, hboot⟩ := mp2_interior_bootstrap (A_max := A_max) (M_B := M_B) (C₁ := C₁) (C₂ := C₂)
    (by positivity) (by positivity) (by positivity) (by positivity)
  let C_g_sq : ℝ := 2 * C_boot + 4 * A_max ^ 2
  refine ⟨Real.sqrt C_g_sq + 1, by positivity, ?_⟩
  intro K h hK hh_pos hh_le U hm z₀ _hz₀ hball_sub
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hP1 := hP_norm_le_one hΩ hK_pos hm
  have hBb := hB_bounds hΩ hK_pos hh_pos hm
  -- Rescaled fields `W = (Ps, A₁, A₂)`
  let Ps : ℂ → ℂ := fun w => U.1 (z₀ + w / (K : ℂ))
  let A₁ : ℂ → ℝ := fun w => U.2.1 (z₀ + w / (K : ℂ)) / K
  let A₂ : ℂ → ℝ := fun w => U.2.2 (z₀ + w / (K : ℂ)) / K
  let W : Field := (Ps, A₁, A₂)
  let Bs : ℂ → ℝ := B W
  have hscale_cd : ContDiff ℝ smTop (fun w : ℂ => z₀ + w / (K : ℂ)) :=
    contDiff_const.add (contDiff_id.div_const _)
  have hPs_cd : ContDiff ℝ smTop Ps := hm.1.1.comp hscale_cd
  have hA₁_cd : ContDiff ℝ smTop A₁ := (hm.1.2.1.comp hscale_cd).div_const _
  have hA₂_cd : ContDiff ℝ smTop A₂ := (hm.1.2.2.comp hscale_cd).div_const _
  have hmem_Ω : ∀ w ∈ Metric.closedBall (0 : ℂ) 4, z₀ + w / (K : ℂ) ∈ Ω := fun w hw => by
    apply hball_sub
    have h1 : ‖w‖ ≤ 4 := by simpa [Metric.mem_closedBall] using hw
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_div, Complex.norm_of_nonneg hK_pos.le, abs_of_pos hK_pos] using
      div_le_div_of_nonneg_right h1 hK_pos.le
  -- Derivative scaling lemmas
  have hdx_sc : ∀ {f : ℂ → ℝ}, ContDiff ℝ smTop f → ∀ w,
      dx (fun z => f (z₀ + z / (K : ℂ))) w = dx f (z₀ + w / (K : ℂ)) / K := fun {f} hf w => by
    have hl : HasDerivAt (fun t : ℝ => z₀ + (w + (t : ℂ)) / (K : ℂ)) ((1 / K : ℝ) : ℂ) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w).div_const (K : ℂ) |>.const_add z₀
      exact this.congr_deriv (by push_cast; simp)
    have hfat : HasFDerivAt f (fderiv ℝ f (z₀ + w / (K : ℂ))) (z₀ + (w + ((0 : ℝ) : ℂ)) / (K : ℂ)) := by
      simpa only [Complex.ofReal_zero, add_zero] using (hf.differentiable smTop_ne_zero (z₀ + w / (K : ℂ))).hasFDerivAt
    have hc := hfat.comp_hasDerivAt (0 : ℝ) hl
    have hd : dx (fun z => f (z₀ + z / (K : ℂ))) w = fderiv ℝ f (z₀ + w / (K : ℂ)) ((1 / K : ℝ) : ℂ) := hc.deriv
    rw [hd, show ((1 / K : ℝ) : ℂ) = (1 / K) • (1 : ℂ) by simp, map_smul,
        ← dx_eq_fderiv (hf.differentiable smTop_ne_zero _), smul_eq_mul]; ring
  have hdy_sc : ∀ {f : ℂ → ℝ}, ContDiff ℝ smTop f → ∀ w,
      dy (fun z => f (z₀ + z / (K : ℂ))) w = dy f (z₀ + w / (K : ℂ)) / K := fun {f} hf w => by
    have hl : HasDerivAt (fun t : ℝ => z₀ + (w + Complex.I * (t : ℂ)) / (K : ℂ)) ((1 / K : ℝ) • Complex.I) 0 := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w).div_const (K : ℂ) |>.const_add z₀
      exact this.congr_deriv (by simp [Complex.real_smul]; ring)
    have hfat : HasFDerivAt f (fderiv ℝ f (z₀ + w / (K : ℂ))) (z₀ + (w + Complex.I * ((0 : ℝ) : ℂ)) / (K : ℂ)) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hf.differentiable smTop_ne_zero (z₀ + w / (K : ℂ))).hasFDerivAt
    have hc := hfat.comp_hasDerivAt (0 : ℝ) hl
    have hd : dy (fun z => f (z₀ + z / (K : ℂ))) w = fderiv ℝ f (z₀ + w / (K : ℂ)) ((1 / K : ℝ) • Complex.I) := hc.deriv
    rw [hd, map_smul, ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _), smul_eq_mul]; ring
  have hcovX_sc : ∀ w, covX W w = covX U (z₀ + w / (K : ℂ)) / (K : ℂ) :=
    fun w => (hcov_sc_helper hK_pos z₀ hm.1.1 w).1
  have hcovY_sc : ∀ w, covY W w = covY U (z₀ + w / (K : ℂ)) / (K : ℂ) :=
    fun w => (hcov_sc_helper hK_pos z₀ hm.1.1 w).2
  have hBs_sc : ∀ w, Bs w = B U (z₀ + w / (K : ℂ)) / K ^ 2 := fun w => by
    dsimp [Bs, B, W, A₁, A₂]
    have h1 : dx (fun z => U.2.2 (z₀ + z / (K : ℂ)) / K) w = dx (fun z => U.2.2 (z₀ + z / (K : ℂ))) w / K := by
      dsimp [dx]
      exact (((hasDerivAt_x_comp ((hm.1.2.2.comp hscale_cd).differentiable smTop_ne_zero w)).congr_deriv
        (dx_eq_fderiv ((hm.1.2.2.comp hscale_cd).differentiable smTop_ne_zero w)).symm).div_const K).deriv
    have h2 : dy (fun z => U.2.1 (z₀ + z / (K : ℂ)) / K) w = dy (fun z => U.2.1 (z₀ + z / (K : ℂ))) w / K := by
      dsimp [dy]
      exact (((hasDerivAt_y_comp ((hm.1.2.1.comp hscale_cd).differentiable smTop_ne_zero w)).congr_deriv
        (dy_eq_fderiv ((hm.1.2.1.comp hscale_cd).differentiable smTop_ne_zero w)).symm).div_const K).deriv
    rw [h1, h2, hdx_sc hm.1.2.2 w, hdy_sc hm.1.2.1 w]; ring
  have hBs_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 4, 0 ≤ Bs w ∧ Bs w ≤ 2 * C₀ := fun w hw => by
    rw [hBs_sc w]
    obtain ⟨hb0, hb1⟩ := hBb _ (subset_closure (hmem_Ω w hw))
    exact ⟨div_nonneg hb0 (sq_nonneg K),
      (div_le_iff₀ (sq_pos_of_pos hK_pos)).mpr (by linarith only [hb1, hh_le])⟩
  have hPs_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 4, ‖Ps w‖ ≤ 1 := fun w hw =>
    hP1 _ (subset_closure (hmem_Ω w hw))
  have hBs_grad_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) 4,
      dx Bs w ^ 2 + dy Bs w ^ 2 ≤ ‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2 := fun w hw => by
    have hBs_eq : Bs = fun z => B U (z₀ + z / (K : ℂ)) / K ^ 2 := funext hBs_sc
    have hdx_b : dx Bs w = dx (B U) (z₀ + w / (K : ℂ)) / K ^ 3 := by
      rw [hBs_eq]
      have : dx (fun z => B U (z₀ + z / (K : ℂ)) / K ^ 2) w = dx (fun z => B U (z₀ + z / (K : ℂ))) w / K ^ 2 := by
        dsimp [dx]
        exact (((hasDerivAt_x_comp (((contDiff_B hm.1).comp hscale_cd).differentiable smTop_ne_zero w)).congr_deriv
          (dx_eq_fderiv (((contDiff_B hm.1).comp hscale_cd).differentiable smTop_ne_zero w)).symm).div_const _).deriv
      rw [this, hdx_sc (contDiff_B hm.1) w]; ring
    have hdy_b : dy Bs w = dy (B U) (z₀ + w / (K : ℂ)) / K ^ 3 := by
      rw [hBs_eq]
      have : dy (fun z => B U (z₀ + z / (K : ℂ)) / K ^ 2) w = dy (fun z => B U (z₀ + z / (K : ℂ))) w / K ^ 2 := by
        dsimp [dy]
        exact (((hasDerivAt_y_comp (((contDiff_B hm.1).comp hscale_cd).differentiable smTop_ne_zero w)).congr_deriv
          (dy_eq_fderiv (((contDiff_B hm.1).comp hscale_cd).differentiable smTop_ne_zero w)).symm).div_const _).deriv
      rw [this, hdy_sc (contDiff_B hm.1) w]; ring
    rw [hdx_b, hdy_b, hdx_B hΩ hK_pos hm _ (subset_closure (hmem_Ω w hw)),
        hdy_B hΩ hK_pos hm _ (subset_closure (hmem_Ω w hw))]
    have hcx_n : ‖covX W w‖ ^ 2 = ‖covX U (z₀ + w / (K : ℂ))‖ ^ 2 / K ^ 2 := by
      rw [hcovX_sc w, norm_div, Complex.norm_of_nonneg hK_pos.le, div_pow]
    have hcy_n : ‖covY W w‖ ^ 2 = ‖covY U (z₀ + w / (K : ℂ))‖ ^ 2 / K ^ 2 := by
      rw [hcovY_sc w, norm_div, Complex.norm_of_nonneg hK_pos.le, div_pow]
    rw [hcx_n, hcy_n]
    have hp := hPs_bd w hw
    have h1 : (-(starRingEnd ℂ (U.1 (z₀ + w / (K : ℂ))) * covY U (z₀ + w / (K : ℂ))).im) ^ 2 ≤
        ‖covY U (z₀ + w / (K : ℂ))‖ ^ 2 := by
      rw [neg_sq]
      calc _ ≤ ‖starRingEnd ℂ (U.1 (z₀ + w / (K : ℂ))) * covY U (z₀ + w / (K : ℂ))‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖Ps w‖ ^ 2 * ‖covY U (z₀ + w / (K : ℂ))‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covY U (z₀ + w / (K : ℂ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hp, norm_nonneg (Ps w)]) (sq_nonneg _)
        _ = _ := one_mul _
    have h2 : (starRingEnd ℂ (U.1 (z₀ + w / (K : ℂ))) * covX U (z₀ + w / (K : ℂ))).im ^ 2 ≤
        ‖covX U (z₀ + w / (K : ℂ))‖ ^ 2 := by
      calc _ ≤ ‖starRingEnd ℂ (U.1 (z₀ + w / (K : ℂ))) * covX U (z₀ + w / (K : ℂ))‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖Ps w‖ ^ 2 * ‖covX U (z₀ + w / (K : ℂ))‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covX U (z₀ + w / (K : ℂ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hp, norm_nonneg (Ps w)]) (sq_nonneg _)
        _ = _ := one_mul _
    have hk6 : K ^ 2 ≤ K ^ 6 := by
      have : 1 ≤ K ^ 4 := one_le_pow₀ hK
      nlinarith only [this, sq_nonneg K]
    rw [div_pow, div_pow, show (K ^ 3) ^ 2 = K ^ 6 by ring, ← add_div]
    calc ((-(starRingEnd ℂ (U.1 (z₀ + w / (K : ℂ))) * covY U (z₀ + w / (K : ℂ))).im) ^ 2 +
            (starRingEnd ℂ (U.1 (z₀ + w / (K : ℂ))) * covX U (z₀ + w / (K : ℂ))).im ^ 2) / K ^ 6
        ≤ (‖covY U (z₀ + w / (K : ℂ))‖ ^ 2 + ‖covX U (z₀ + w / (K : ℂ))‖ ^ 2) / K ^ 6 :=
          div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity)
      _ ≤ (‖covY U (z₀ + w / (K : ℂ))‖ ^ 2 + ‖covX U (z₀ + w / (K : ℂ))‖ ^ 2) / K ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk6
      _ = ‖covX U (z₀ + w / (K : ℂ))‖ ^ 2 / K ^ 2 + ‖covY U (z₀ + w / (K : ℂ))‖ ^ 2 / K ^ 2 := by ring
  -- Rescaled weak Euler-Lagrange equation for `V ∈ C_c^∞(ball 0 3.9, ℂ)`.
  have hweak_W : ∀ V : ℂ → ℂ, ContDiff ℝ smTop V → HasCompactSupport V →
      tsupport V ⊆ Metric.ball (0 : ℂ) (39 / 10) →
      ∫ w in Metric.ball (0 : ℂ) (39 / 10),
        ((covX W w * starRingEnd ℂ (covX (V, A₁, A₂) w)).re +
         (covY W w * starRingEnd ℂ (covY (V, A₁, A₂) w)).re -
         (1 / 2) * (1 - ‖Ps w‖ ^ 2) * (Ps w * starRingEnd ℂ (V w)).re) = 0 :=
    fun V hV_cd hV_cs hV_ts => mp2_int_weak_W hΩ hK_pos hm hball_sub V hV_cd hV_cs hV_ts
  -- Step 1: Universal `H¹` bound `∫_{closedBall 0 3} (‖covX W‖² + ‖covY W‖²) ≤ C₁`
  have hH1_W : ∫ w in Metric.closedBall (0 : ℂ) 3, (‖covX W w‖ ^ 2 + ‖covY W w‖ ^ 2) ≤ C₁ :=
    mp2_int_h1 hM₀_pos hM₀ hPs_cd hA₁_cd hA₂_cd hPs_bd hweak_W
  -- Steps 2-5: Coulomb gauge + GL PDE + bootstrap!
  have hW0 : ‖covX W 0‖ ^ 2 + ‖covY W 0‖ ^ 2 ≤ C_g_sq :=
    mp2_int_coulomb hC₀ hPs_cd hA₁_cd hA₂_cd hPs_bd hBs_bd hBs_grad_bd hweak_W hH1_W hboot
  have hU0 : ‖covX U z₀‖ ^ 2 + ‖covY U z₀‖ ^ 2 = (‖covX W 0‖ ^ 2 + ‖covY W 0‖ ^ 2) * K ^ 2 := by
    have hx := hcovX_sc 0; have hy := hcovY_sc 0
    simp only [zero_div, add_zero] at hx hy
    rw [hx, hy, norm_div, norm_div, Complex.norm_of_nonneg hK_pos.le, div_pow, div_pow]
    field_simp [hK_pos.ne']
  rw [hU0]
  have hcsq : C_g_sq ≤ (Real.sqrt C_g_sq + 1) ^ 2 := by
    have hnn : 0 ≤ C_g_sq := by dsimp [C_g_sq]; positivity
    have := Real.sq_sqrt hnn
    nlinarith only [this, Real.sqrt_nonneg C_g_sq]
  nlinarith only [hW0, hcsq, sq_nonneg K]

end GeoMovingDisc
