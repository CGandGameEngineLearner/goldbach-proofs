import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ2Upper

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Pointwise energy expansion when multiplying `U.1` by a smooth complex factor `w`. -/
lemma cov_mul_expand (U : Field) (hU : okS U) {w : ℂ → ℂ} (hw : ContDiff ℝ smTop w) (z : ℂ) :
    covX (fun y => U.1 y * w y, U.2.1, U.2.2) z =
      covX U z * w z + U.1 z * deriv (fun t : ℝ => w (z + (t : ℂ))) 0 ∧
    covY (fun y => U.1 y * w y, U.2.1, U.2.2) z =
      covY U z * w z + U.1 z * deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0 := by
  have hdx_lin : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
  have hdy_lin : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
  have hPx : HasDerivAt (fun t : ℝ => U.1 (z + (t : ℂ))) (deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hU.1.differentiable smTop_ne_zero z).hasFDerivAt) hdx_lin).differentiableAt.hasDerivAt
  have hPy : HasDerivAt (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hU.1.differentiable smTop_ne_zero z).hasFDerivAt) hdy_lin).differentiableAt.hasDerivAt
  have hwx : HasDerivAt (fun t : ℝ => w (z + (t : ℂ))) (deriv (fun t : ℝ => w (z + (t : ℂ))) 0) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hw.differentiable smTop_ne_zero z).hasFDerivAt) hdx_lin).differentiableAt.hasDerivAt
  have hwy : HasDerivAt (fun t : ℝ => w (z + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hw.differentiable smTop_ne_zero z).hasFDerivAt) hdy_lin).differentiableAt.hasDerivAt
  constructor
  · dsimp [covX]
    have hd := (hPx.mul hwx).deriv
    change deriv (fun t : ℝ => U.1 (z + (t : ℂ)) * w (z + (t : ℂ))) 0 = _ at hd
    rw [hd]; simp only [Complex.ofReal_zero, add_zero]; ring
  · dsimp [covY]
    have hd := (hPy.mul hwy).deriv
    change deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ)) * w (z + Complex.I * (t : ℂ))) 0 = _ at hd
    rw [hd]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring

/-- Clean energy difference bound for multiplying `U.1` by `w = g * exp(i θ)` with `0 ≤ g ≤ 1`. -/
lemma norm_sq_cov_vortex_step' (a b : ℂ) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (dg η : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖a * ((g : ℂ) * u) + b * (((dg : ℂ) + Complex.I * ((g * η : ℝ) : ℂ)) * u)‖ ^ 2 - ‖a‖ ^ 2 ≤
    ‖b‖ ^ 2 * (dg ^ 2 + g ^ 2 * η ^ 2) + 2 * g * |dg| * ‖a‖ * ‖b‖ +
    2 * g ^ 2 * η * (starRingEnd ℂ b * a).im := by
  have hfac : a * ((g : ℂ) * u) + b * (((dg : ℂ) + Complex.I * ((g * η : ℝ) : ℂ)) * u) =
      (a * (g : ℂ) + b * ((dg : ℂ) + Complex.I * ((g * η : ℝ) : ℂ))) * u := by ring
  rw [hfac, norm_mul, hu, mul_one]
  have hns : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hkey : ‖a * (g : ℂ) + b * ((dg : ℂ) + Complex.I * ((g * η : ℝ) : ℂ))‖ ^ 2 =
      g ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 * (dg ^ 2 + g ^ 2 * η ^ 2) +
      2 * g * dg * (a * starRingEnd ℂ b).re + 2 * g ^ 2 * η * (starRingEnd ℂ b * a).im := by
    simp only [hns, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hre_bd : dg * (a * starRingEnd ℂ b).re ≤ |dg| * (‖a‖ * ‖b‖) :=
    (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])) (abs_nonneg _)
  have hgsq : g ^ 2 * ‖a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    have : g ^ 2 ≤ 1 := by nlinarith only [hg0, hg1]
    nlinarith only [this, sq_nonneg ‖a‖]
  nlinarith only [hkey, hre_bd, hgsq, hg0]

lemma coreCut_d_zero_of_gt {K : ℝ} (hK : 0 < K) (x z : ℂ) (hlt : 1 / K < ‖z - x‖) :
    dx (coreCut K x) z = 0 ∧ dy (coreCut K x) z = 0 := by
  have hev : coreCut K x =ᶠ[𝓝 z] fun _ => 1 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z (sub_pos.mpr hlt)) fun y hy =>
      coreCut_one_of_ge hK x y (by
        have h1 : ‖z - y‖ < ‖z - x‖ - 1 / K := by simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hy
        have ht : ‖z - x‖ ≤ ‖y - x‖ + ‖z - y‖ := by
          calc ‖z - x‖ = ‖(y - x) + (z - y)‖ := by congr 1; ring
            _ ≤ ‖y - x‖ + ‖z - y‖ := norm_add_le _ _
        linarith only [ht, h1])
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
    have he1 : (fun t : ℝ => coreCut K x (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 1 :=
      hev.comp_tendsto (by simpa using hc.tendsto)
    dsimp [dx]; rw [he1.deriv_eq, deriv_const]
  · have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
    have he1 : (fun t : ℝ => coreCut K x (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 1 :=
      hev.comp_tendsto (by simpa using hc.tendsto)
    dsimp [dy]; rw [he1.deriv_eq, deriv_const]

private lemma deriv_ramp_nonneg (u : ℝ) : 0 ≤ deriv ramp u := by
  by_cases hu0 : u ≤ 0
  · by_cases hlt : u < 0
    · have hev : ramp =ᶠ[𝓝 u] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun v hv => ramp_zero_of_nonpos hv.le
      rw [hev.deriv_eq, deriv_const]
    · have : u = 0 := le_antisymm hu0 (not_lt.mp hlt); rw [this]
      have hd := (contDiff_ramp.differentiable smTop_ne_zero 0).hasDerivAt
      have hlim : Tendsto (fun t : ℝ => (ramp t - ramp 0) / t) (𝓝[>] 0) (𝓝 (deriv ramp 0)) :=
        hd.tendsto_slope_zero_right.congr fun t => by simp [smul_eq_mul, inv_mul_eq_div]
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht =>
        div_nonneg (by rw [ramp_zero_of_nonpos le_rfl, sub_zero]; exact (ramp_mem_Icc t).1) (Set.mem_Ioi.mp ht).le)
  · by_cases hu1 : 1 ≤ u
    · by_cases hgt : 1 < u
      · have hev : ramp =ᶠ[𝓝 u] fun _ => 1 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun v hv => ramp_one_of_ge_one hv.le
        rw [hev.deriv_eq, deriv_const]
      · have : u = 1 := le_antisymm (not_lt.mp hgt) hu1; rw [this]
        have hd := (contDiff_ramp.differentiable smTop_ne_zero 1).hasDerivAt
        have hlim : Tendsto (fun t : ℝ => (ramp (1 + t) - ramp 1) / t) (𝓝[>] 0) (𝓝 (deriv ramp 1)) :=
          hd.tendsto_slope_zero_right.congr fun t => by simp [smul_eq_mul, inv_mul_eq_div]
        have h0 : Tendsto (fun t : ℝ => (ramp (1 + t) - ramp 1) / t) (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => by
            simp [ramp_one_of_ge_one (by linarith only [Set.mem_Ioi.mp ht] : 1 ≤ 1 + t), ramp_one_of_ge_one le_rfl])
        linarith only [tendsto_nhds_unique hlim h0]
    · push Not at hu0 hu1
      have hden := ramp_den_pos u
      have hd1 : HasDerivAt (fun v => expNegInvGlue v) (Real.exp (-u⁻¹) * (u ^ 2)⁻¹) u := by
        have hev : expNegInvGlue =ᶠ[𝓝 u] fun v => Real.exp (-v⁻¹) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hu0) fun v hv => by dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr hv)]
        have h0 : HasDerivAt (fun v : ℝ => -v⁻¹) ((u ^ 2)⁻¹) u := by
          convert (hasDerivAt_inv hu0.ne').neg using 1; field_simp [hu0.ne']
        exact h0.exp.congr_of_eventuallyEq hev
      have hd2 : HasDerivAt (fun v => expNegInvGlue (1 - v)) (-(Real.exp (-(1 - u)⁻¹) * ((1 - u) ^ 2)⁻¹)) u := by
        have h1u : 0 < 1 - u := sub_pos.mpr hu1
        have hev : (fun v => expNegInvGlue (1 - v)) =ᶠ[𝓝 u] fun v => Real.exp (-(1 - v)⁻¹) :=
          Filter.eventually_of_mem (Iio_mem_nhds hu1) fun v hv => by
            dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr (sub_pos.mpr hv))]
        have hs : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
        have h0 : HasDerivAt (fun v : ℝ => -(1 - v)⁻¹) (-(((1 - u) ^ 2)⁻¹)) u := by
          have hi : HasDerivAt (fun v : ℝ => (1 - v)⁻¹) (-((1 - u) ^ 2)⁻¹ * -1) u :=
            (hasDerivAt_inv h1u.ne').comp u hs
          exact hi.neg.congr_deriv (by ring)
        exact h0.exp.congr_of_eventuallyEq hev |>.congr_deriv (by ring)
      have hdr := (hd1.div (hd1.add hd2) hden.ne').deriv
      rw [show deriv ramp u = _ from hdr]
      refine div_nonneg ?_ (sq_nonneg _)
      have he1 : expNegInvGlue u = Real.exp (-u⁻¹) := by
        dsimp [expNegInvGlue]; rw [ite_eq_right (not_le.mpr hu0)]
      have hB := expNegInvGlue.nonneg (1 - u)
      dsimp only [Pi.add_apply]
      rw [he1]
      nlinarith only [hB, mul_nonneg (Real.exp_pos (-u⁻¹)).le (inv_nonneg.mpr (sq_nonneg u)),
        mul_nonneg (Real.exp_pos (-(1 - u)⁻¹)).le (inv_nonneg.mpr (sq_nonneg (1 - u))),
        (Real.exp_pos (-u⁻¹)).le]

private lemma vt_ramp_comp {f : ℝ → ℝ} {df : ℝ} (hf : HasDerivAt f df 0) :
    HasDerivAt (fun t : ℝ => ramp (f t)) (deriv ramp (f 0) * df) 0 :=
  ((contDiff_ramp.differentiable smTop_ne_zero (f 0)).hasDerivAt).comp 0 hf

lemma coreCut_curl_eta_nonneg {K : ℝ} (hK : 0 < K) (x z : ℂ) :
    0 ≤ 2 * coreCut K x z * (dx (coreCut K x) z * etaY x z - dy (coreCut K x) z * etaX x z) := by
  by_cases hzx : z = x
  · subst hzx; simp [coreCut_zero_of_le hK z z (by simp; positivity)]
  · have hr_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    let a0 : ℝ := (1 / (2 * K)) ^ 2
    let d0 : ℝ := (1 / K) ^ 2 - a0
    have hd0_pos : 0 < d0 := by
      have : d0 = 3 / (4 * K ^ 2) := by dsimp [d0, a0]; field_simp [hK.ne']; ring
      rw [this]; positivity
    let u : ℝ := (‖z - x‖ ^ 2 - a0) / d0
    have hsq_d : ∀ c : ℝ, HasDerivAt (fun t : ℝ => (c + t) ^ 2) (2 * c) 0 := fun c => by
      have h1 : HasDerivAt (fun t : ℝ => c + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add c
      exact ((h1.mul h1).congr_of_eventuallyEq (Eventually.of_forall fun t => sq (c + t))).congr_deriv (by ring)
    have hdx_c : dx (coreCut K x) z = deriv ramp u * (2 * (z.re - x.re) / d0) := by
      have hf1 : (fun t : ℝ => (‖z + (t : ℂ) - x‖ ^ 2 - a0) / d0) =
          fun t : ℝ => (((z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) - a0) / d0 := funext fun t => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
      have hd1 : HasDerivAt (fun t : ℝ => (((z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) - a0) / d0)
          (2 * (z.re - x.re) / d0) 0 :=
        (((hsq_d (z.re - x.re)).add_const ((z.im - x.im) ^ 2)).sub_const a0).div_const d0
      have hval : (((z.re - x.re + 0) ^ 2 + (z.im - x.im) ^ 2) - a0) / d0 = u := by
        dsimp [u]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      dsimp [dx, coreCut]; rw [show (fun t : ℝ => ramp ((‖z + (t : ℂ) - x‖ ^ 2 - a0) / d0)) =
        fun t : ℝ => ramp ((((z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) - a0) / d0) from
          funext fun t => congrArg ramp (congrFun hf1 t), (vt_ramp_comp hd1).deriv, hval]
    have hdy_c : dy (coreCut K x) z = deriv ramp u * (2 * (z.im - x.im) / d0) := by
      have hf1 : (fun t : ℝ => (‖z + Complex.I * (t : ℂ) - x‖ ^ 2 - a0) / d0) =
          fun t : ℝ => (((z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2) - a0) / d0 := funext fun t => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
      have hd1 : HasDerivAt (fun t : ℝ => (((z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2) - a0) / d0)
          (2 * (z.im - x.im) / d0) 0 :=
        (((hsq_d (z.im - x.im)).const_add ((z.re - x.re) ^ 2)).sub_const a0).div_const d0
      have hval : (((z.re - x.re) ^ 2 + (z.im - x.im + 0) ^ 2) - a0) / d0 = u := by
        dsimp [u]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      dsimp [dy, coreCut]; rw [show (fun t : ℝ => ramp ((‖z + Complex.I * (t : ℂ) - x‖ ^ 2 - a0) / d0)) =
        fun t : ℝ => ramp ((((z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2) - a0) / d0) from
          funext fun t => congrArg ramp (congrFun hf1 t), (vt_ramp_comp hd1).deriv, hval]
    have hns : (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 = ‖z - x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h1 : dx (coreCut K x) z * etaY x z - dy (coreCut K x) z * etaX x z = deriv ramp u * (2 / d0) := by
      rw [hdx_c, hdy_c]; dsimp [etaX, etaY]; field_simp [hr_pos.ne', hd0_pos.ne']; rw [← hns]; ring
    rw [h1]
    exact mul_nonneg (mul_nonneg (by norm_num) (coreCut_mem_Icc K x z).1)
      (mul_nonneg (deriv_ramp_nonneg u) (by positivity))

open scoped Classical in
/-- Single-point `MP1` magnetic field bound `|B U z - h| ≤ log K / 2 + C` given `‖D_A P‖_∞ ≤ C_g K`. -/
lemma mp1_pointwise {Ω : Set ℂ} (hΩ : SmoothDom Ω) {D : ℝ} (hD : 1 ≤ D)
    (hΩD : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D)
    {C_g C_r : ℝ} (hCg : 0 < C_g) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    {K h : ℝ} (hK : 1 ≤ K)
    {U : Field} (hm : hMin Ω K h U)
    (hgrad : ∀ z ∈ closure Ω, ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2) :
    ∀ z ∈ closure Ω,
      |B U z - h| ≤ Real.log K / 2 + (Real.log (2 * D) / 2 + 8 * C_r ^ 2 + 4 * C_r * C_g + C_g + 1) := by
  intro x hx
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hP1 := hP_norm_le_one hΩ hK_pos hm
  have hBfr : ∀ z ∈ frontier Ω, B U z - h = 0 := fun z hz => by linarith only [hB_frontier hΩ hK_pos hm z hz]
  have hBgrad : ∀ z ∈ Ω, dx (fun w => B U w - h) z ^ 2 + dy (fun w => B U w - h) z ^ 2 ≤ (C_g * K) ^ 2 := by
    intro z hz
    rw [show dx (fun w => B U w - h) z = dx (B U) z from by dsimp [dx]; exact deriv_sub_const h,
        show dy (fun w => B U w - h) z = dy (B U) z from by dsimp [dy]; exact deriv_sub_const h,
        hdx_B hΩ hK_pos hm z (subset_closure hz), hdy_B hΩ hK_pos hm z (subset_closure hz)]
    have h1 : (-(starRingEnd ℂ (U.1 z) * covY U z).im) ^ 2 ≤ ‖covY U z‖ ^ 2 := by
      rw [neg_sq]
      calc (starRingEnd ℂ (U.1 z) * covY U z).im ^ 2
          ≤ ‖starRingEnd ℂ (U.1 z) * covY U z‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖U.1 z‖ ^ 2 * ‖covY U z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covY U z‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hP1 z (subset_closure hz), norm_nonneg (U.1 z)]) (sq_nonneg _)
        _ = ‖covY U z‖ ^ 2 := one_mul _
    have h2 : (starRingEnd ℂ (U.1 z) * covX U z).im ^ 2 ≤ ‖covX U z‖ ^ 2 := by
      calc (starRingEnd ℂ (U.1 z) * covX U z).im ^ 2
          ≤ ‖starRingEnd ℂ (U.1 z) * covX U z‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖U.1 z‖ ^ 2 * ‖covX U z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covX U z‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hP1 z (subset_closure hz), norm_nonneg (U.1 z)]) (sq_nonneg _)
        _ = ‖covX U z‖ ^ 2 := one_mul _
    linarith only [h1, h2, hgrad z (subset_closure hz)]
  let Yext : ℂ → ℝ := fun z => if z ∈ Ω then B U z - h else 0
  have hYlip := zero_ext_lipschitz hΩ.1 (mul_pos hCg hK_pos).le ((contDiff_B hm.1).sub contDiff_const) hBfr hBgrad
  have hYext_x : Yext x = B U x - h := by
    dsimp [Yext]; by_cases hxin : x ∈ Ω
    · simp [hxin]
    · simp [hBfr x ⟨hx, fun hi => hxin (interior_subset hi)⟩]
  -- Test both signs `s = ±1` using `w_s(z) = wPt K x z` (`s = 1`) or `starRingEnd ℂ (wPt K x z)` (`s = -1`).
  have hsign : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      -2 * Real.pi * (s * (B U x - h)) ≤
        Real.pi * Real.log K + (Real.pi * Real.log (2 * D) + 16 * Real.pi * C_r ^ 2 +
          8 * Real.pi * C_r * C_g + 2 * Real.pi * C_g + Real.pi / 8) := by
    intro s hs
    let w : ℂ → ℂ := fun z => if s = 1 then wPt K x z else starRingEnd ℂ (wPt K x z)
    have hw_cd : ContDiff ℝ smTop w := by
      rcases hs with rfl | rfl
      · simpa [w] using contDiff_wPt hK_pos x
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        have hw' : w = fun z => Complex.conjCLE (wPt K x z) := funext fun z => by simp [w, hne]
        rw [hw']
        exact Complex.conjCLE.contDiff.comp (contDiff_wPt hK_pos x)
    let W : Field := (fun z => U.1 z * w z, U.2.1, U.2.2)
    have hW_ok : okS W := ⟨hm.1.1.mul hw_cd, hm.1.2.1, hm.1.2.2⟩
    have hmin_le : 0 ≤ hEnergy Ω K h W - hEnergy Ω K h U := sub_nonneg.mpr (hm.2 W hW_ok)
    have hId := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hm.1)
    have hWd := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hW_ok)
    have hdiff_eq : hEnergy Ω K h W - hEnergy Ω K h U = ∫ z in Ω, (hDens K h W z - hDens K h U z) := by
      dsimp [hEnergy, energy]; exact (MeasureTheory.integral_sub hWd hId).symm
    let v₁ : ℂ → ℝ := fun z => coreCut K x z ^ 2 * etaX x z
    let v₂ : ℂ → ℝ := fun z => coreCut K x z ^ 2 * etaY x z
    have hv₁_cd : ContDiff ℝ smTop v₁ := by
      have : v₁ = fun z => ((coreCut K x z ^ 2 : ℝ) : ℂ).re * etaX x z := rfl
      have hcd_loc : ContDiff ℝ smTop (fun z => if z = x then (0 : ℝ) else coreCut K x z ^ 2 * etaX x z) := by
        rw [contDiff_iff_contDiffAt]; intro z
        by_cases hzx : z = x
        · subst hzx
          have hev : (fun y => if y = z then (0 : ℝ) else coreCut K z y ^ 2 * etaX z y) =ᶠ[𝓝 z] fun _ => 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * K))) fun y hy => by
              by_cases hyz : y = z
              · simp [hyz]
              · simp [hyz, coreCut_zero_of_le hK_pos z y (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le)]
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hne_ev : ∀ᶠ y in 𝓝 z, y ≠ x := isOpen_ne.mem_nhds hzx
          have hns_pos : ‖z - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx))
          have hcd_eta : ContDiffAt ℝ smTop (etaX x) z := by
            have hnsq_cd : ContDiff ℝ smTop (fun y : ℂ => ‖y - x‖ ^ 2) := by
              have : (fun y : ℂ => ‖y - x‖ ^ 2) = fun y => (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 :=
                funext fun y => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
              rw [this]
              exact (((Complex.reCLM.contDiff).sub contDiff_const).pow 2).add
                (((Complex.imCLM.contDiff).sub contDiff_const).pow 2)
            exact ((Complex.imCLM.contDiff.sub contDiff_const).neg.contDiffAt).div hnsq_cd.contDiffAt hns_pos
          exact (((contDiff_coreCut hK_pos x).pow 2).contDiffAt.mul hcd_eta).congr_of_eventuallyEq
            (hne_ev.mono fun y hy => by simp [hy])
      have hv1_eq : v₁ = fun z => if z = x then (0 : ℝ) else coreCut K x z ^ 2 * etaX x z := funext fun z => by
        by_cases hzx : z = x
        · subst hzx; simp [v₁, coreCut_zero_of_le hK_pos z z (by simp; positivity)]
        · simp [v₁, hzx]
      rw [hv1_eq]; exact hcd_loc
    have hv₂_cd : ContDiff ℝ smTop v₂ := by
      have hcd_loc : ContDiff ℝ smTop (fun z => if z = x then (0 : ℝ) else coreCut K x z ^ 2 * etaY x z) := by
        rw [contDiff_iff_contDiffAt]; intro z
        by_cases hzx : z = x
        · subst hzx
          have hev : (fun y => if y = z then (0 : ℝ) else coreCut K z y ^ 2 * etaY z y) =ᶠ[𝓝 z] fun _ => 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * K))) fun y hy => by
              by_cases hyz : y = z
              · simp [hyz]
              · simp [hyz, coreCut_zero_of_le hK_pos z y (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le)]
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hne_ev : ∀ᶠ y in 𝓝 z, y ≠ x := isOpen_ne.mem_nhds hzx
          have hns_pos : ‖z - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx))
          have hcd_eta : ContDiffAt ℝ smTop (etaY x) z := by
            have hnsq_cd : ContDiff ℝ smTop (fun y : ℂ => ‖y - x‖ ^ 2) := by
              have : (fun y : ℂ => ‖y - x‖ ^ 2) = fun y => (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 :=
                funext fun y => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
              rw [this]
              exact (((Complex.reCLM.contDiff).sub contDiff_const).pow 2).add
                (((Complex.imCLM.contDiff).sub contDiff_const).pow 2)
            exact ((Complex.reCLM.contDiff.sub contDiff_const).contDiffAt).div hnsq_cd.contDiffAt hns_pos
          exact (((contDiff_coreCut hK_pos x).pow 2).contDiffAt.mul hcd_eta).congr_of_eventuallyEq
            (hne_ev.mono fun y hy => by simp [hy])
      have hv2_eq : v₂ = fun z => if z = x then (0 : ℝ) else coreCut K x z ^ 2 * etaY x z := funext fun z => by
        by_cases hzx : z = x
        · subst hzx; simp [v₂, coreCut_zero_of_le hK_pos z z (by simp; positivity)]
        · simp [v₂, hzx]
      rw [hv2_eq]; exact hcd_loc
    -- Pointwise upper bound on `hDens K h W z - hDens K h U z`
    let term_g : ℂ → ℝ := fun z => dx (coreCut K x) z ^ 2 + dy (coreCut K x) z ^ 2
    let term_e : ℂ → ℝ := fun z => coreCut K x z ^ 2 * (etaX x z ^ 2 + etaY x z ^ 2)
    let term_r : ℂ → ℝ := fun z => (Metric.closedBall x (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z
    let term_p : ℂ → ℝ := fun z => (Metric.closedBall x (1 / K)).indicator (fun _ => K ^ 2 / 4) z
    let term_c : ℂ → ℝ := fun z => (starRingEnd ℂ (U.1 z) * covX U z).im * v₁ z +
      (starRingEnd ℂ (U.1 z) * covY U z).im * v₂ z
    have hpt : ∀ z ∈ Ω, hDens K h W z - hDens K h U z ≤
        (term_g z + term_e z + term_r z + term_p z) / 2 + s * term_c z := by
      intro z hz
      rw [hDens_eq, hDens_eq]
      have hB_eq : B W z = B U z := rfl
      rw [hB_eq]
      have hpot : K ^ 2 * (1 - ‖W.1 z‖ ^ 2) ^ 2 / 4 - K ^ 2 * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4 ≤ term_p z := by
        have hnw : ‖W.1 z‖ = ‖U.1 z‖ * coreCut K x z := by
          dsimp [W, w]; rw [norm_mul]
          rcases hs with rfl | rfl
          · simp [norm_wPt]
          · have hne : (-1 : ℝ) ≠ 1 := by norm_num
            simp [hne, norm_wPt]
        by_cases hb : z ∈ Metric.closedBall x (1 / K)
        · dsimp [term_p]; rw [Set.indicator_of_mem hb]
          have hP := hP1 z (subset_closure hz)
          have hg := coreCut_mem_Icc K x z
          have hle1 : ‖U.1 z‖ * coreCut K x z ≤ 1 := by
            calc ‖U.1 z‖ * coreCut K x z ≤ ‖U.1 z‖ * 1 := mul_le_mul_of_nonneg_left hg.2 (norm_nonneg _)
              _ ≤ 1 := by linarith only [hP]
          have h1 : 0 ≤ 1 - ‖W.1 z‖ ^ 2 := by rw [hnw]; nlinarith only [hle1, mul_nonneg (norm_nonneg (U.1 z)) hg.1]
          have h2 : 1 - ‖W.1 z‖ ^ 2 ≤ 1 := by linarith only [sq_nonneg ‖W.1 z‖]
          have hsq : (1 - ‖W.1 z‖ ^ 2) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
          nlinarith only [hsq, sq_nonneg K, sq_nonneg (1 - ‖U.1 z‖ ^ 2)]
        · dsimp [term_p]; rw [Set.indicator_of_notMem hb]
          have hge : 1 / K ≤ ‖z - x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)).le
          rw [hnw, coreCut_one_of_ge hK_pos x z hge, mul_one, sub_self]
      have hcx_cy := cov_mul_expand U hm.1 hw_cd z
      have hg01 := coreCut_mem_Icc K x z
      have hP := hP1 z (subset_closure hz)
      have hcov_bd : (‖covX W z‖ ^ 2 - ‖covX U z‖ ^ 2) + (‖covY W z‖ ^ 2 - ‖covY U z‖ ^ 2) ≤
          term_g z + term_e z + term_r z + 2 * s * term_c z := by
        by_cases hzx : z = x
        · subst hzx
          have hgz : coreCut K z z = 0 := coreCut_zero_of_le hK_pos z z (by simp; positivity)
          have hwx0 : deriv (fun t : ℝ => w (z + (t : ℂ))) 0 = 0 := by
            have hev : (fun t : ℝ => w (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (2 * K))) fun t ht => by
                have hnt : ‖(z + (t : ℂ)) - z‖ ≤ 1 / (2 * K) := by
                  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]; exact (by simpa using ht : |t| < _).le
                dsimp [w]; split_ifs <;> simp [wPt, coreCut_zero_of_le hK_pos z _ hnt]
            rw [hev.deriv_eq, deriv_const]
          have hwy0 : deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0 = 0 := by
            have hev : (fun t : ℝ => w (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (2 * K))) fun t ht => by
                have hnt : ‖(z + Complex.I * (t : ℂ)) - z‖ ≤ 1 / (2 * K) := by
                  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact (by simpa using ht : |t| < _).le
                dsimp [w]; split_ifs <;> simp [wPt, coreCut_zero_of_le hK_pos z _ hnt]
            rw [hev.deriv_eq, deriv_const]
          have hcx0 : covX W z = 0 := by
            change covX (fun y => U.1 y * w y, U.2.1, U.2.2) z = 0
            rw [hcx_cy.1, hwx0]; dsimp [w]; split_ifs <;> simp [wPt]
          have hcy0 : covY W z = 0 := by
            change covY (fun y => U.1 y * w y, U.2.1, U.2.2) z = 0
            rw [hcx_cy.2, hwy0]; dsimp [w]; split_ifs <;> simp [wPt]
          rw [hcx0, hcy0, norm_zero]
          have hnn1 : 0 ≤ term_g z := by dsimp [term_g]; positivity
          have hnn2 : 0 ≤ term_e z := by dsimp [term_e]; positivity
          have hnn3 : 0 ≤ term_r z := by dsimp [term_r]; exact Set.indicator_nonneg (fun _ _ => by positivity) _
          have hc0 : term_c z = 0 := by simp [term_c, v₁, v₂, hgz]
          rw [hc0]; linarith only [hnn1, hnn2, hnn3, sq_nonneg ‖covX U z‖, sq_nonneg ‖covY U z‖]
        · let u : ℂ := if s = 1 then (z - x) / (‖z - x‖ : ℂ) else starRingEnd ℂ ((z - x) / (‖z - x‖ : ℂ))
          have hu_n : ‖u‖ = 1 := by
            have hnp : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
            dsimp [u]; split_ifs
            · rw [norm_div, Complex.norm_of_nonneg hnp.le, div_self hnp.ne']
            · rw [Complex.norm_conj, norm_div, Complex.norm_of_nonneg hnp.le, div_self hnp.ne']
          have hw_eq : w z = (coreCut K x z : ℂ) * u := by
            dsimp [w, u]; split_ifs
            · simp [wPt, hzx]
            · simp [wPt, hzx, map_mul, Complex.conj_ofReal]
          have hdwx : deriv (fun t : ℝ => w (z + (t : ℂ))) 0 =
              ((dx (coreCut K x) z : ℂ) + Complex.I * ((coreCut K x z * (s * etaX x z) : ℝ) : ℂ)) * u := by
            rcases hs with rfl | rfl
            · simp only [w, u, ↓reduceIte]; rw [deriv_wPt_x hK_pos x z, ite_eq_right hzx]
              simp only [wPt, hzx, ↓reduceIte, Complex.ofReal_mul, one_mul]; ring
            · have hne : (-1 : ℝ) ≠ 1 := by norm_num
              have hfx : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
              have hdw_x : HasDerivAt (fun t : ℝ => wPt K x (z + (t : ℂ))) (deriv (fun t : ℝ => wPt K x (z + (t : ℂ))) 0) 0 :=
                ((HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => z + (t : ℂ)) (l := wPt K x)
                  (by simpa using ((contDiff_wPt hK_pos x).differentiable smTop_ne_zero z).hasFDerivAt) hfx).differentiableAt).hasDerivAt
              have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (wPt K x (z + (t : ℂ))))
                  (starRingEnd ℂ (deriv (fun t : ℝ => wPt K x (z + (t : ℂ))) 0)) 0 :=
                Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdw_x
              simp only [w, u, hne, ↓reduceIte]; rw [hc.deriv, deriv_wPt_x hK_pos x z, ite_eq_right hzx]
              simp only [wPt, hzx, ↓reduceIte, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
                Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, one_mul]; ring
          have hdwy : deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0 =
              ((dy (coreCut K x) z : ℂ) + Complex.I * ((coreCut K x z * (s * etaY x z) : ℝ) : ℂ)) * u := by
            rcases hs with rfl | rfl
            · simp only [w, u, ↓reduceIte]; rw [deriv_wPt_y hK_pos x z, ite_eq_right hzx]
              simp only [wPt, hzx, ↓reduceIte, Complex.ofReal_mul, one_mul]; ring
            · have hne : (-1 : ℝ) ≠ 1 := by norm_num
              have hfy : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
                simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
              have hdw_y : HasDerivAt (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ))) (deriv (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ))) 0) 0 :=
                ((HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => z + Complex.I * (t : ℂ)) (l := wPt K x)
                  (by simpa using ((contDiff_wPt hK_pos x).differentiable smTop_ne_zero z).hasFDerivAt) hfy).differentiableAt).hasDerivAt
              have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (wPt K x (z + Complex.I * (t : ℂ))))
                  (starRingEnd ℂ (deriv (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ))) 0)) 0 :=
                Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdw_y
              simp only [w, u, hne, ↓reduceIte]; rw [hc.deriv, deriv_wPt_y hK_pos x z, ite_eq_right hzx]
              simp only [wPt, hzx, ↓reduceIte, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
                Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, one_mul]; ring
          have h1 := norm_sq_cov_vortex_step' (covX U z) (U.1 z) hg01.1 hg01.2 (dx (coreCut K x) z) (s * etaX x z) u hu_n
          have h2 := norm_sq_cov_vortex_step' (covY U z) (U.1 z) hg01.1 hg01.2 (dy (coreCut K x) z) (s * etaY x z) u hu_n
          have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
          change ‖covX (fun y => U.1 y * w y, U.2.1, U.2.2) z‖ ^ 2 - ‖covX U z‖ ^ 2 +
            (‖covY (fun y => U.1 y * w y, U.2.1, U.2.2) z‖ ^ 2 - ‖covY U z‖ ^ 2) ≤ _
          rw [hcx_cy.1, hcx_cy.2, hw_eq, hdwx, hdwy]
          have hP2 : ‖U.1 z‖ ^ 2 ≤ 1 := by nlinarith only [hP, norm_nonneg (U.1 z)]
          have hcross_bd : 2 * coreCut K x z * |dx (coreCut K x) z| * ‖covX U z‖ * ‖U.1 z‖ +
              2 * coreCut K x z * |dy (coreCut K x) z| * ‖covY U z‖ * ‖U.1 z‖ ≤ term_r z := by
            by_cases hb : z ∈ Metric.closedBall x (1 / K)
            · dsimp [term_r]; rw [Set.indicator_of_mem hb]
              obtain ⟨hgd1, hgd2⟩ := coreCut_grad_bound hK_pos hCr x z
              have hgr := hgrad z (subset_closure hz)
              have hcx_le : ‖covX U z‖ ≤ C_g * K := by
                have := Real.sqrt_le_sqrt (show ‖covX U z‖ ^ 2 ≤ (C_g * K) ^ 2 by nlinarith only [hgr, sq_nonneg ‖covY U z‖])
                rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
              have hcy_le : ‖covY U z‖ ≤ C_g * K := by
                have := Real.sqrt_le_sqrt (show ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2 by nlinarith only [hgr, sq_nonneg ‖covX U z‖])
                rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at this
              have hcs : |dx (coreCut K x) z| * ‖covX U z‖ + |dy (coreCut K x) z| * ‖covY U z‖ ≤ 8 * C_r * C_g * K ^ 2 := by
                have ha := mul_le_mul hgd1 hcx_le (norm_nonneg _) (by positivity)
                have hb' := mul_le_mul hgd2 hcy_le (norm_nonneg _) (by positivity)
                linarith only [ha, hb']
              have hg_p : coreCut K x z * ‖U.1 z‖ ≤ 1 := by
                calc coreCut K x z * ‖U.1 z‖ ≤ 1 * ‖U.1 z‖ := mul_le_mul_of_nonneg_right hg01.2 (norm_nonneg _)
                  _ ≤ 1 := by linarith only [hP]
              calc 2 * coreCut K x z * |dx (coreCut K x) z| * ‖covX U z‖ * ‖U.1 z‖ +
                    2 * coreCut K x z * |dy (coreCut K x) z| * ‖covY U z‖ * ‖U.1 z‖
                  = 2 * (coreCut K x z * ‖U.1 z‖) * (|dx (coreCut K x) z| * ‖covX U z‖ + |dy (coreCut K x) z| * ‖covY U z‖) := by ring
                _ ≤ 2 * 1 * (8 * C_r * C_g * K ^ 2) :=
                    mul_le_mul (by linarith only [hg_p]) hcs (by positivity) (by norm_num)
                _ = 16 * C_r * C_g * K ^ 2 := by ring
            · dsimp [term_r]; rw [Set.indicator_of_notMem hb]
              have hlt : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)
              obtain ⟨hdx0, hdy0⟩ := coreCut_d_zero_of_gt hK_pos x z hlt
              simp [hdx0, hdy0]
          have hgx_sq : dx (coreCut K x) z ^ 2 + coreCut K x z ^ 2 * (s * etaX x z) ^ 2 =
              dx (coreCut K x) z ^ 2 + coreCut K x z ^ 2 * etaX x z ^ 2 := by rw [mul_pow, hs2, one_mul]
          have hgy_sq : dy (coreCut K x) z ^ 2 + coreCut K x z ^ 2 * (s * etaY x z) ^ 2 =
              dy (coreCut K x) z ^ 2 + coreCut K x z ^ 2 * etaY x z ^ 2 := by rw [mul_pow, hs2, one_mul]
          dsimp [term_g, term_e, term_c, v₁, v₂]
          nlinarith only [h1, h2, hP2, hgx_sq, hgy_sq, hcross_bd, sq_nonneg (dx (coreCut K x) z), sq_nonneg (dy (coreCut K x) z),
            sq_nonneg (coreCut K x z * etaX x z), sq_nonneg (coreCut K x z * etaY x z)]
      linarith only [hcov_bd, hpot]
    -- Integrability & bounds for all 5 terms on `Ω`
    have hI_g : IntegrableOn term_g Ω :=
      intOn_of_contOn_compact hΩ.2.2.1
        (((contDiff_dx (contDiff_coreCut hK_pos x)).continuous.pow 2).add
         ((contDiff_dy (contDiff_coreCut hK_pos x)).continuous.pow 2)).continuousOn
    have hI_e : IntegrableOn term_e Ω := by
      have hc : Continuous term_e := by
        refine (Continuous.congr (f := fun z => if z = x then (0 : ℝ) else coreCut K x z ^ 2 * (‖z - x‖ ^ 2)⁻¹) ?_ ?_)
        · rw [continuous_iff_continuousAt]; intro z
          by_cases hzx : z = x
          · subst hzx
            have hev : (fun y => if y = z then (0 : ℝ) else coreCut K z y ^ 2 * (‖y - z‖ ^ 2)⁻¹) =ᶠ[𝓝 z] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * K))) fun y hy => by
                by_cases hyz : y = z
                · simp [hyz]
                · simp [hyz, coreCut_zero_of_le hK_pos z y (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le)]
            exact continuousAt_const.congr hev.symm
          · have hne_ev : ∀ᶠ y in 𝓝 z, y ≠ x := isOpen_ne.mem_nhds hzx
            exact (((contDiff_coreCut hK_pos x).continuous.pow 2).continuousAt.mul
              (((continuous_id.sub continuous_const).norm.pow 2).continuousAt.inv₀
                (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx))))).congr
              (hne_ev.mono fun y hy => by simp [hy])
        · intro z; by_cases hzx : z = x
          · subst hzx; simp [term_e, coreCut_zero_of_le hK_pos z z (by simp; positivity)]
          · simp [term_e, hzx, eta_sq_eq x z hzx]
      exact intOn_of_contOn_compact hΩ.2.2.1 hc.continuousOn
    have hvol_ball : (volume (Metric.closedBall x (1 / K))).toReal = Real.pi / K ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / K), ENNReal.coe_toReal]
      change (1 / K) ^ 2 * Real.pi = Real.pi / K ^ 2
      field_simp [hK_pos.ne']
    have hI_r : IntegrableOn term_r Ω :=
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (C := 16 * C_r * C_g * K ^ 2) (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne)).integrableOn
    have hI_p : IntegrableOn term_p Ω :=
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (C := K ^ 2 / 4) (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne)).integrableOn
    have hI_c : IntegrableOn term_c Ω :=
      intOn_of_contOn_compact hΩ.2.2.1
        (((Complex.continuous_im.comp ((Complex.continuous_conj.comp hm.1.1.continuous).mul (contDiff_covX hm.1).continuous)).mul hv₁_cd.continuous).add
         ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hm.1.1.continuous).mul (contDiff_covY hm.1).continuous)).mul hv₂_cd.continuous)).continuousOn
    -- Bound 1: `∫_Ω term_g ≤ 32 * π * C_r²`
    have hbd_g : ∫ z in Ω, term_g z ≤ 32 * Real.pi * C_r ^ 2 := by
      have hgu : Integrable term_g := by
        refine (((contDiff_dx (contDiff_coreCut hK_pos x)).continuous.pow 2).add
          ((contDiff_dy (contDiff_coreCut hK_pos x)).continuous.pow 2)).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1 / K)) fun z hz => ?_
        by_contra hb
        have hlt : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)
        obtain ⟨hdx0, hdy0⟩ := coreCut_d_zero_of_gt hK_pos x z hlt
        exact hz (by simp [hdx0, hdy0])
      calc ∫ z in Ω, term_g z ≤ ∫ z : ℂ, term_g z :=
            setIntegral_le_integral hgu (Filter.Eventually.of_forall fun _ => by dsimp [term_g]; positivity)
        _ ≤ 32 * Real.pi * C_r ^ 2 := coreCut_grad_sq_integral hK_pos hCr x
    -- Bound 2: `∫_Ω term_e ≤ 2 * π * log K + 2 * π * log (2 * D)`
    have hbd_e : ∫ z in Ω, term_e z ≤ 2 * Real.pi * Real.log K + 2 * Real.pi * Real.log (2 * D) := by
      let A : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ D}
      have hA_m : MeasurableSet A :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const) |>.measurableSet
      have hA_c : IsCompact A := (isCompact_closedBall x D).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
         (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        (fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2)
      have hinv_i : IntegrableOn (fun z => (‖z - x‖ ^ 2)⁻¹) A :=
        (continuousOn_inv₀.comp ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
          fun z (hz : z ∈ A) => pow_ne_zero 2 (lt_of_lt_of_le (by positivity) hz.1).ne').integrableOn_compact hA_c
      have hmono : ∫ z in Ω, term_e z ≤ ∫ z in A, (‖z - x‖ ^ 2)⁻¹ := by
        have hsub : ∫ z in Ω, term_e z = ∫ z in Ω ∩ A, term_e z := by
          rw [← setIntegral_indicator hA_m]
          refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
          by_cases hmem : z ∈ A
          · simp [Set.indicator_of_mem hmem]
          · simp [Set.indicator_of_notMem hmem]
            have hlt : ‖z - x‖ < 1 / (2 * K) := by
              by_contra hge; push Not at hge
              exact hmem ⟨hge, hΩD z (subset_closure hz) x hx⟩
            simp [term_e, coreCut_zero_of_le hK_pos x z hlt.le]
        rw [hsub]
        calc ∫ z in Ω ∩ A, term_e z ≤ ∫ z in Ω ∩ A, (‖z - x‖ ^ 2)⁻¹ :=
              setIntegral_mono_on (hI_e.mono_set Set.inter_subset_left) (hinv_i.mono_set Set.inter_subset_right)
                (hΩ.1.measurableSet.inter hA_m) fun z hz => by
                  have hne : z ≠ x := fun h => by
                    have h1 : 1 / (2 * K) ≤ ‖z - x‖ := hz.2.1
                    rw [h, sub_self, norm_zero] at h1; linarith only [h1, show (0 : ℝ) < 1 / (2 * K) by positivity]
                  dsimp [term_e]; rw [eta_sq_eq x z hne]
                  have hg := coreCut_mem_Icc K x z
                  have hg2 : coreCut K x z ^ 2 ≤ 1 := by nlinarith only [hg.1, hg.2]
                  calc coreCut K x z ^ 2 * (‖z - x‖ ^ 2)⁻¹ ≤ 1 * (‖z - x‖ ^ 2)⁻¹ :=
                        mul_le_mul_of_nonneg_right hg2 (by positivity)
                    _ = (‖z - x‖ ^ 2)⁻¹ := one_mul _
          _ ≤ ∫ z in A, (‖z - x‖ ^ 2)⁻¹ :=
              setIntegral_mono_set hinv_i (Filter.Eventually.of_forall fun _ => by positivity)
                (Filter.Eventually.of_forall Set.inter_subset_right)
      have hab : 1 / (2 * K) ≤ D := by
        have : 1 / (2 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hK]
        linarith only [this, hD]
      rw [integral_inv_norm_sq_annulus x (by positivity) hab] at hmono
      have hlog : Real.log (D / (1 / (2 * K))) = Real.log K + Real.log (2 * D) := by
        rw [show D / (1 / (2 * K)) = K * (2 * D) by field_simp [hK_pos.ne'],
            Real.log_mul hK_pos.ne' (by positivity)]
      rw [hlog] at hmono; linarith only [hmono]
    -- Bound 3: `∫_Ω term_r ≤ 16 * π * C_r * C_g`
    have hbd_r : ∫ z in Ω, term_r z ≤ 16 * Real.pi * C_r * C_g := by
      have hu : ∫ z in Ω, term_r z ≤ ∫ z : ℂ, term_r z :=
        setIntegral_le_integral ((integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (C := 16 * C_r * C_g * K ^ 2) (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne))
          (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
      have hev_r : ∫ z : ℂ, term_r z = Real.pi / K ^ 2 * (16 * C_r * C_g * K ^ 2) := by
        change ∫ z : ℂ, (Metric.closedBall x (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z = _
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real, hvol_ball]
      rw [hev_r] at hu
      calc ∫ z in Ω, term_r z ≤ Real.pi / K ^ 2 * (16 * C_r * C_g * K ^ 2) := hu
        _ = 16 * Real.pi * C_r * C_g := by field_simp [hK_pos.ne']
    -- Bound 4: `∫_Ω term_p ≤ π / 4`
    have hbd_p : ∫ z in Ω, term_p z ≤ Real.pi / 4 := by
      have hu : ∫ z in Ω, term_p z ≤ ∫ z : ℂ, term_p z :=
        setIntegral_le_integral ((integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (C := K ^ 2 / 4) (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne))
          (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
      have hev_p : ∫ z : ℂ, term_p z = Real.pi / K ^ 2 * (K ^ 2 / 4) := by
        change ∫ z : ℂ, (Metric.closedBall x (1 / K)).indicator (fun _ => K ^ 2 / 4) z = _
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real, hvol_ball]
      rw [hev_p] at hu
      calc ∫ z in Ω, term_p z ≤ Real.pi / K ^ 2 * (K ^ 2 / 4) := hu
        _ = Real.pi / 4 := by field_simp [hK_pos.ne']
    -- Bound 5: `s * ∫_Ω term_c ≤ 2 * π * s * (B U x - h) + 2 * π * C_g`
    have hbd_c : s * ∫ z in Ω, term_c z ≤ 2 * Real.pi * (s * (B U x - h)) + 2 * Real.pi * C_g := by
      have hterm_c_eq : ∫ z in Ω, term_c z = ∫ z in Ω, (B U z - h) * (dx v₂ z - dy v₁ z) :=
        ibp_vortex_cross hΩ hK_pos hm hv₁_cd hv₂_cd
      rw [hterm_c_eq]
      have hdiv_eq : ∀ z, dx v₂ z - dy v₁ z = 2 * coreCut K x z *
          (dx (coreCut K x) z * etaY x z - dy (coreCut K x) z * etaX x z) := fun z => by
        have h := div_coreCut_sq_eta hK_pos x z
        dsimp only at h
        rw [h]
        split_ifs with hzx
        · subst hzx; simp [coreCut_zero_of_le hK_pos z z (by simp; positivity)]
        · rfl
      let ρ : ℂ → ℝ := fun z => dx v₂ z - dy v₁ z
      have hρ_supp : ∀ z, z ∉ Metric.closedBall x (1 / K) → ρ z = 0 := fun z hz => by
        dsimp [ρ]; rw [hdiv_eq z]
        have hlt : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
        obtain ⟨hdx0, hdy0⟩ := coreCut_d_zero_of_gt hK_pos x z hlt
        simp [hdx0, hdy0]
      have hρ_nn : ∀ z, 0 ≤ ρ z := fun z => by
        dsimp [ρ]; rw [hdiv_eq z]; exact coreCut_curl_eta_nonneg hK_pos x z
      have hρ_cd : ContDiff ℝ smTop ρ := (contDiff_dx hv₂_cd).sub (contDiff_dy hv₁_cd)
      have hρ_cs : HasCompactSupport ρ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1 / K)) fun z hz => by
          by_contra hb; exact hz (hρ_supp z hb)
      have hρ_int : Integrable ρ := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
      have hρ_tot : ∫ z : ℂ, ρ z = 2 * Real.pi := integral_div_coreCut_sq_eta hK_pos x
      have hYext_ρ_eq : ∫ z in Ω, (B U z - h) * ρ z = ∫ z : ℂ, Yext z * ρ z := by
        have h1 : ∫ z in Ω, (B U z - h) * ρ z = ∫ z in Ω, Yext z * ρ z :=
          setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by dsimp [Yext]; rw [ite_eq_left hz]
        rw [h1]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          have : Yext z = 0 := by dsimp [Yext]; exact ite_eq_right fun h => (hz h).elim
          rw [this, zero_mul]
      have hYext_ρ_i : Integrable (fun z => Yext z * ρ z) :=
        ((hρ_int.const_mul (|Yext x| + C_g)).mono'
          (by
            have hYc : Continuous Yext := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (C_g * K))
              fun a b => by
                rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
                exact hYlip a b).continuous
            exact (hYc.mul hρ_cd.continuous).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            by_cases hb : z ∈ Metric.closedBall x (1 / K)
            · have hdiff : |Yext z - Yext x| ≤ C_g := by
                have := hYlip z x
                have hzx : ‖z - x‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
                calc |Yext z - Yext x| ≤ C_g * K * ‖z - x‖ := this
                  _ ≤ C_g * K * (1 / K) := mul_le_mul_of_nonneg_left hzx (by positivity)
                  _ = C_g := by field_simp [hK_pos.ne']
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
              have : |Yext z| ≤ |Yext x| + C_g := by linarith only [abs_sub_abs_le_abs_sub (Yext z) (Yext x), hdiff]
              exact mul_le_mul_of_nonneg_right this (hρ_nn z)
            · simp [hρ_supp z hb]))
      have hpt_c : ∀ z, s * (Yext z * ρ z) ≤ s * (Yext x * ρ z) + C_g * ρ z := fun z => by
        by_cases hb : z ∈ Metric.closedBall x (1 / K)
        · have hdiff : |Yext z - Yext x| ≤ C_g := by
            have := hYlip z x
            have hzx : ‖z - x‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
            calc |Yext z - Yext x| ≤ C_g * K * ‖z - x‖ := this
              _ ≤ C_g * K * (1 / K) := mul_le_mul_of_nonneg_left hzx (by positivity)
              _ = C_g := by field_simp [hK_pos.ne']
          have h1 : s * (Yext z - Yext x) ≤ C_g := by
            rcases hs with rfl | rfl
            · linarith only [(abs_le.mp hdiff).2]
            · linarith only [(abs_le.mp hdiff).1]
          have := mul_le_mul_of_nonneg_right h1 (hρ_nn z)
          linarith only [this]
        · simp [hρ_supp z hb]
      rw [hYext_ρ_eq, ← MeasureTheory.integral_const_mul]
      calc ∫ z : ℂ, s * (Yext z * ρ z)
          ≤ ∫ z : ℂ, (s * (Yext x * ρ z) + C_g * ρ z) :=
            MeasureTheory.integral_mono (hYext_ρ_i.const_mul s)
              (((hρ_int.const_mul (Yext x)).const_mul s).add (hρ_int.const_mul C_g)) hpt_c
        _ = (s * Yext x + C_g) * ∫ z : ℂ, ρ z := by
            rw [MeasureTheory.integral_add ((hρ_int.const_mul (Yext x)).const_mul s) (hρ_int.const_mul C_g),
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; ring
        _ = 2 * Real.pi * (s * (B U x - h)) + 2 * Real.pi * C_g := by rw [hρ_tot, hYext_x]; ring
    have hRHS_i : IntegrableOn (fun z => (term_g z + term_e z + term_r z + term_p z) / 2 + s * term_c z) Ω :=
      ((((hI_g.add hI_e).add hI_r).add hI_p).div_const 2).add (hI_c.const_mul s)
    have htot := setIntegral_mono_on (hWd.sub hId) hRHS_i hΩ.1.measurableSet hpt
    have hlhs : ∫ z in Ω, (hDens K h W z - hDens K h U z) ≤
        ∫ z in Ω, ((term_g z + term_e z + term_r z + term_p z) / 2 + s * term_c z) := htot
    have hge_i : IntegrableOn (fun z => term_g z + term_e z) Ω := hI_g.add hI_e
    have hger_i : IntegrableOn (fun z => term_g z + term_e z + term_r z) Ω := hge_i.add hI_r
    have hgerp_i : IntegrableOn (fun z => term_g z + term_e z + term_r z + term_p z) Ω := hger_i.add hI_p
    rw [← hdiff_eq,
        MeasureTheory.integral_add (hgerp_i.div_const 2) (hI_c.const_mul s),
        MeasureTheory.integral_div,
        MeasureTheory.integral_add hger_i hI_p,
        MeasureTheory.integral_add hge_i hI_r,
        MeasureTheory.integral_add hI_g hI_e,
        MeasureTheory.integral_const_mul] at hlhs
    linarith only [hmin_le, hlhs, hbd_g, hbd_e, hbd_r, hbd_p, hbd_c]
  have h1 := hsign 1 (Or.inl rfl)
  have h2 := hsign (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> nlinarith only [h1, h2, Real.pi_pos]


end GeoMovingDisc
