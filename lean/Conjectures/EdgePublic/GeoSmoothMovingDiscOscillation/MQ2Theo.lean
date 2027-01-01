import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexTheo
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2DivCurl

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

private lemma hasDerivAt_x_at {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 :=
  (hasDerivAt_x_comp hf).congr_deriv (dx_eq_fderiv hf).symm

private lemma hasDerivAt_y_at {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 :=
  (hasDerivAt_y_comp hf).congr_deriv (dy_eq_fderiv hf).symm

private lemma eta_curl_zero (a z : ℂ) (hne : z ≠ a) :
    dx (etaY a) z - dy (etaX a) z = 0 := by
  have hr2 : 0 < ‖z - a‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hns : ∀ w : ℂ, ‖w - a‖ ^ 2 = (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hdx_r : HasDerivAt (fun t : ℝ => (z.re - a.re + t) ^ 2 + (z.im - a.im) ^ 2)
      (2 * (z.re - a.re)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z.re - a.re + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.re - a.re)
    exact ((h1.pow 2).add_const _).congr_deriv (by ring)
  have hdy_r : HasDerivAt (fun t : ℝ => (z.re - a.re) ^ 2 + (z.im - a.im + t) ^ 2)
      (2 * (z.im - a.im)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z.im - a.im + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.im - a.im)
    exact ((h1.pow 2).const_add _).congr_deriv (by ring)
  have hnr0 : (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 ≠ 0 := by rw [← hns z]; exact hr2.ne'
  have h1 : dx (etaY a) z = (((z.re - a.re) ^ 2 + (z.im - a.im) ^ 2) - 2 * (z.re - a.re) ^ 2) /
      ((z.re - a.re) ^ 2 + (z.im - a.im) ^ 2) ^ 2 := by
    have heq : (fun t : ℝ => etaY a (z + (t : ℂ))) =
        fun t : ℝ => (z.re - a.re + t) / ((z.re - a.re + t) ^ 2 + (z.im - a.im) ^ 2) := funext fun t => by
      dsimp [etaY]; rw [hns]; simp [add_sub_right_comm]
    have hnum : HasDerivAt (fun t : ℝ => z.re - a.re + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.re - a.re)
    have hq := (hnum.div hdx_r (by simpa using hnr0)).deriv
    dsimp [dx]; rw [heq]; exact hq.trans (by simp; ring)
  have h2 : dy (etaX a) z = (-(((z.re - a.re) ^ 2 + (z.im - a.im) ^ 2)) + 2 * (z.im - a.im) ^ 2) /
      ((z.re - a.re) ^ 2 + (z.im - a.im) ^ 2) ^ 2 := by
    have heq : (fun t : ℝ => etaX a (z + Complex.I * (t : ℂ))) =
        fun t : ℝ => -(z.im - a.im + t) / ((z.re - a.re) ^ 2 + (z.im - a.im + t) ^ 2) := funext fun t => by
      dsimp [etaX]; rw [hns]; simp [add_sub_right_comm]
    have hnum : HasDerivAt (fun t : ℝ => -(z.im - a.im + t)) (-1) 0 := by
      exact ((hasDerivAt_id (0 : ℝ)).const_add (z.im - a.im)).neg.congr_deriv (by ring)
    have hq := (hnum.div hdy_r (by simpa using hnr0)).deriv
    dsimp [dy]; rw [heq]; exact hq.trans (by simp; ring)
  rw [h1, h2]; ring

private lemma contDiffAt_etaX_of_ne {a z : ℂ} (hne : z ≠ a) : ContDiffAt ℝ smTop (etaX a) z := by
  have hns : (fun w : ℂ => ‖w - a‖ ^ 2) = fun w => (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 :=
    funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hd : ContDiff ℝ smTop (fun w : ℂ => ‖w - a‖ ^ 2) := by
    rw [hns]; exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  exact ((Complex.imCLM.contDiff.sub contDiff_const).neg.contDiffAt).div hd.contDiffAt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

private lemma contDiffAt_etaY_of_ne {a z : ℂ} (hne : z ≠ a) : ContDiffAt ℝ smTop (etaY a) z := by
  have hns : (fun w : ℂ => ‖w - a‖ ^ 2) = fun w => (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 :=
    funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hd : ContDiff ℝ smTop (fun w : ℂ => ‖w - a‖ ^ 2) := by
    rw [hns]; exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  exact ((Complex.reCLM.contDiff.sub contDiff_const).contDiffAt).div hd.contDiffAt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

private lemma eta_abs_le_inv_norm (a z : ℂ) (hne : z ≠ a) :
    |etaX a z| ≤ (‖z - a‖)⁻¹ ∧ |etaY a z| ≤ (‖z - a‖)⁻¹ := by
  have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  constructor
  · dsimp [etaX]; rw [abs_div, abs_neg, abs_of_pos (pow_pos hp 2)]
    exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm (z - a)) (by positivity)).trans_eq
      (by field_simp [hp.ne'])
  · dsimp [etaY]; rw [abs_div, abs_of_pos (pow_pos hp 2)]
    exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm (z - a)) (by positivity)).trans_eq
      (by field_simp [hp.ne'])

private lemma integral_curl_rem_zero {K : ℝ} (hK : 0 < K) {x y : ℂ} (hd : 4 / K < ‖x - y‖) :
    let g₁ := coreCut K x
    ∫ z : ℂ, 2 * g₁ z * (dx g₁ z * etaY y z - dy g₁ z * etaX y z) = 0 := by
  intro g₁
  let g₂ := coreCut K y
  let fx : ℂ → ℝ := fun z => (g₁ z ^ 2 - 1) * (g₂ z * etaX y z)
  let fy : ℂ → ℝ := fun z => (g₁ z ^ 2 - 1) * (g₂ z * etaY y z)
  have hge_y : ∀ z ∈ Metric.closedBall x (1 / K), 3 / K ≤ ‖z - y‖ := fun z hz => by
    have hzx : ‖z - x‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have ht : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; ring
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
    linarith only [hd, hzx, ht, show (4 : ℝ) / K - 1 / K = 3 / K by ring]
  have hgn_cd : ∀ (a : ℂ) (f : ℂ → ℝ), (∀ z, z ≠ a → ContDiffAt ℝ smTop f z) →
      ContDiff ℝ smTop (fun z => coreCut K a z * f z) := fun a f hf =>
    contDiff_iff_contDiffAt.mpr fun z => by
      by_cases hb : ‖z - a‖ < 1 / (2 * K)
      · have hev : (fun w => coreCut K a w * f w) =ᶠ[𝓝 z] fun _ => 0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hb))
            fun w hw => by
              have hw' : ‖w - a‖ ≤ 1 / (2 * K) := (by simpa [Metric.mem_ball, dist_eq_norm] using hw : ‖w - a‖ < _).le
              simp [coreCut_zero_of_le hK a w hw']
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hne : z ≠ a := fun h => by rw [h, sub_self, norm_zero] at hb; exact hb (by positivity)
        exact (contDiff_coreCut hK a).contDiffAt.mul (hf z hne)
  have hfx_cd : ContDiff ℝ smTop fx :=
    (((contDiff_coreCut hK x).pow 2).sub contDiff_const).mul (hgn_cd y (etaX y) fun _ => contDiffAt_etaX_of_ne)
  have hfy_cd : ContDiff ℝ smTop fy :=
    (((contDiff_coreCut hK x).pow 2).sub contDiff_const).mul (hgn_cd y (etaY y) fun _ => contDiffAt_etaY_of_ne)
  have hfx_cs : HasCompactSupport fx :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1 / K)) fun z hz => by
      by_contra hb
      have hge : 1 / K ≤ ‖z - x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)).le
      exact hz (by simp [fx, g₁, coreCut_one_of_ge hK x z hge])
  have hfy_cs : HasCompactSupport fy :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1 / K)) fun z hz => by
      by_contra hb
      have hge : 1 / K ≤ ‖z - x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)).le
      exact hz (by simp [fy, g₁, coreCut_one_of_ge hK x z hge])
  have hpt : ∀ z : ℂ, 2 * g₁ z * (dx g₁ z * etaY y z - dy g₁ z * etaX y z) = dx fy z - dy fx z := fun z => by
    by_cases hb : z ∈ Metric.closedBall x (1 / K)
    · have hzy : 3 / K ≤ ‖z - y‖ := hge_y z hb
      have hne_y : z ≠ y := fun h => by rw [h, sub_self, norm_zero] at hzy; linarith only [hzy, show (0 : ℝ) < 3 / K by positivity]
      have hopen : ∀ᶠ w in 𝓝 z, 1 / K < ‖w - y‖ :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / K)) fun w hw => by
          have hwz : ‖w - z‖ < 1 / K := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have ht : ‖z - y‖ ≤ ‖w - y‖ + ‖w - z‖ := by
            calc ‖z - y‖ = ‖(w - y) - (w - z)‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          linarith only [hzy, hwz, ht, show (3 : ℝ) / K - 1 / K = 2 / K by ring, show (1 : ℝ) / K < 2 / K by linarith only [show (0 : ℝ) < 1 / K by positivity, show (2 : ℝ) / K - 1 / K = 1 / K by ring]]
      have hev_x : fx =ᶠ[𝓝 z] fun w => (g₁ w ^ 2 - 1) * etaX y w :=
        hopen.mono fun w hw => by simp [fx, g₂, coreCut_one_of_ge hK y w hw.le]
      have hev_y : fy =ᶠ[𝓝 z] fun w => (g₁ w ^ 2 - 1) * etaY y w :=
        hopen.mono fun w hw => by simp [fy, g₂, coreCut_one_of_ge hK y w hw.le]
      have hdx_fy : dx fy z = 2 * g₁ z * dx g₁ z * etaY y z + (g₁ z ^ 2 - 1) * dx (etaY y) z := by
        have hlin : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
          have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
          simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
        have h1 : dx fy z = dx (fun w => (g₁ w ^ 2 - 1) * etaY y w) z := by
          dsimp [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_y hlin)
        rw [h1]
        have hd1 : HasDerivAt (fun t : ℝ => g₁ (z + (t : ℂ)) ^ 2 - 1) (2 * g₁ z * dx g₁ z) 0 :=
          (((hasDerivAt_x_at ((contDiff_coreCut hK x).differentiable smTop_ne_zero z)).pow 2).sub_const 1).congr_deriv
            (by simp only [Complex.ofReal_zero, add_zero]; ring)
        have hd2 : HasDerivAt (fun t : ℝ => etaY y (z + (t : ℂ))) (dx (etaY y) z) 0 :=
          hasDerivAt_x_at ((contDiffAt_etaY_of_ne hne_y).differentiableAt smTop_ne_zero)
        dsimp [dx]; exact (hd1.mul hd2).deriv.trans (by simp only [Complex.ofReal_zero, add_zero]; rfl)
      have hdy_fx : dy fx z = 2 * g₁ z * dy g₁ z * etaX y z + (g₁ z ^ 2 - 1) * dy (etaX y) z := by
        have hlin : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
          have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
        have h1 : dy fx z = dy (fun w => (g₁ w ^ 2 - 1) * etaX y w) z := by
          dsimp [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_x hlin)
        rw [h1]
        have hd1 : HasDerivAt (fun t : ℝ => g₁ (z + Complex.I * (t : ℂ)) ^ 2 - 1) (2 * g₁ z * dy g₁ z) 0 :=
          (((hasDerivAt_y_at ((contDiff_coreCut hK x).differentiable smTop_ne_zero z)).pow 2).sub_const 1).congr_deriv
            (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring)
        have hd2 : HasDerivAt (fun t : ℝ => etaX y (z + Complex.I * (t : ℂ))) (dy (etaX y) z) 0 :=
          hasDerivAt_y_at ((contDiffAt_etaX_of_ne hne_y).differentiableAt smTop_ne_zero)
        dsimp [dy]; exact (hd1.mul hd2).deriv.trans (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; rfl)
      rw [hdx_fy, hdy_fx]
      have hc0 := eta_curl_zero y z hne_y
      nlinarith only [hc0, sq_nonneg (g₁ z)]
    · have hlt : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)
      obtain ⟨hdx0, hdy0⟩ := coreCut_d_zero_of_gt hK x z hlt
      have hev_fx : fx =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds z (sub_pos.mpr hlt)) fun w hw => by
          have hwz : ‖w - z‖ < ‖z - x‖ - 1 / K := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have ht : ‖z - x‖ ≤ ‖w - x‖ + ‖w - z‖ := by
            calc ‖z - x‖ = ‖(w - x) - (w - z)‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          have hwx : 1 / K ≤ ‖w - x‖ := by linarith only [hwz, ht]
          simp [fx, g₁, coreCut_one_of_ge hK x w hwx]
      have hev_fy : fy =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds z (sub_pos.mpr hlt)) fun w hw => by
          have hwz : ‖w - z‖ < ‖z - x‖ - 1 / K := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have ht : ‖z - x‖ ≤ ‖w - x‖ + ‖w - z‖ := by
            calc ‖z - x‖ = ‖(w - x) - (w - z)‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          have hwx : 1 / K ≤ ‖w - x‖ := by linarith only [hwz, ht]
          simp [fy, g₁, coreCut_one_of_ge hK x w hwx]
      dsimp [g₁]
      simp [hdx0, hdy0, GeoFreeBdy.IntReg.dx_zero_of_ev_zero hev_fy, GeoFreeBdy.IntReg.dy_zero_of_ev_zero hev_fx]
  simp_rw [hpt]
  have h1 : Integrable (dx fy) := (contDiff_dx hfy_cd).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dx hfy_cs)
  have h2 : Integrable (dy fx) := (contDiff_dy hfx_cd).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dy hfx_cs)
  rw [integral_sub h1 h2]
  have hx0 : ∫ z : ℂ, dx fy z = 0 := by
    have := ibp_x_univ hfy_cd (contDiff_const (c := (1 : ℝ))) hfy_cs
    have hdx1 : ∀ z, dx (fun _ : ℂ => (1 : ℝ)) z = 0 := fun z => by simp [dx, deriv_const]
    simp [hdx1] at this; linarith only [this]
  have hy0 : ∫ z : ℂ, dy fx z = 0 := by
    have := ibp_y_univ hfx_cd (contDiff_const (c := (1 : ℝ))) hfx_cs
    have hdy1 : ∀ z, dy (fun _ : ℂ => (1 : ℝ)) z = 0 := fun z => by simp [dy, deriv_const]
    simp [hdy1] at this; linarith only [this]
  rw [hx0, hy0, sub_self]

private lemma pair_wBase_deriv_x {K : ℝ} (hK : 0 < K) {x y z : ℂ} (hzx : z ≠ x) (hzy : z ≠ y) :
    let g₁ := coreCut K x; let g₂ := coreCut K y
    let γ : ℂ := ((z - x) / (‖z - x‖ : ℂ)) * starRingEnd ℂ ((z - y) / (‖z - y‖ : ℂ))
    deriv (fun t : ℝ => wPt K x (z + (t : ℂ)) * starRingEnd ℂ (wPt K y (z + (t : ℂ)))) 0 =
      (((g₂ z * dx g₁ z + g₁ z * dx g₂ z : ℝ) : ℂ) +
       Complex.I * ((g₁ z * g₂ z * (etaX x z - etaX y z) : ℝ) : ℂ)) * γ := by
  intro g₁ g₂ γ
  have hd1 : DifferentiableAt ℝ (fun t : ℝ => wPt K x (z + (t : ℂ))) 0 :=
    ((contDiff_wPt hK x).comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
  have hd2_0 : DifferentiableAt ℝ (fun t : ℝ => wPt K y (z + (t : ℂ))) 0 :=
    ((contDiff_wPt hK y).comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
  have hd2 : HasDerivAt (fun t : ℝ => starRingEnd ℂ (wPt K y (z + (t : ℂ))))
      (starRingEnd ℂ (deriv (fun t : ℝ => wPt K y (z + (t : ℂ))) 0)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd2_0.hasDerivAt
  have hm := (hd1.hasDerivAt.mul hd2).deriv
  have hw1 : wPt K x z = (g₁ z : ℂ) * ((z - x) / (‖z - x‖ : ℂ)) := by
    dsimp [wPt, g₁]; rw [ite_eq_right hzx]
  have hw2 : wPt K y z = (g₂ z : ℂ) * ((z - y) / (‖z - y‖ : ℂ)) := by
    dsimp [wPt, g₂]; rw [ite_eq_right hzy]
  have hx1 := deriv_wPt_x hK x z; rw [ite_eq_right hzx] at hx1
  have hx2 := deriv_wPt_x hK y z; rw [ite_eq_right hzy] at hx2
  change deriv (fun t : ℝ => wPt K x (z + (t : ℂ)) * starRingEnd ℂ (wPt K y (z + (t : ℂ)))) 0 = _ at hm
  rw [hm]
  simp only [Complex.ofReal_zero, add_zero]
  rw [hx1, hx2, hw1, hw2]
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  dsimp only [g₁, g₂, γ]; push_cast; ring

private lemma pair_wBase_deriv_y {K : ℝ} (hK : 0 < K) {x y z : ℂ} (hzx : z ≠ x) (hzy : z ≠ y) :
    let g₁ := coreCut K x; let g₂ := coreCut K y
    let γ : ℂ := ((z - x) / (‖z - x‖ : ℂ)) * starRingEnd ℂ ((z - y) / (‖z - y‖ : ℂ))
    deriv (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ)) * starRingEnd ℂ (wPt K y (z + Complex.I * (t : ℂ)))) 0 =
      (((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) +
       Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ)) * γ := by
  intro g₁ g₂ γ
  have hd1 : DifferentiableAt ℝ (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ))) 0 :=
    ((contDiff_wPt hK x).comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0
  have hd2_0 : DifferentiableAt ℝ (fun t : ℝ => wPt K y (z + Complex.I * (t : ℂ))) 0 :=
    ((contDiff_wPt hK y).comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0
  have hd2 : HasDerivAt (fun t : ℝ => starRingEnd ℂ (wPt K y (z + Complex.I * (t : ℂ))))
      (starRingEnd ℂ (deriv (fun t : ℝ => wPt K y (z + Complex.I * (t : ℂ))) 0)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd2_0.hasDerivAt
  have hm := (hd1.hasDerivAt.mul hd2).deriv
  have hw1 : wPt K x z = (g₁ z : ℂ) * ((z - x) / (‖z - x‖ : ℂ)) := by
    dsimp [wPt, g₁]; rw [ite_eq_right hzx]
  have hw2 : wPt K y z = (g₂ z : ℂ) * ((z - y) / (‖z - y‖ : ℂ)) := by
    dsimp [wPt, g₂]; rw [ite_eq_right hzy]
  have hy1 := deriv_wPt_y hK x z; rw [ite_eq_right hzx] at hy1
  have hy2 := deriv_wPt_y hK y z; rw [ite_eq_right hzy] at hy2
  change deriv (fun t : ℝ => wPt K x (z + Complex.I * (t : ℂ)) * starRingEnd ℂ (wPt K y (z + Complex.I * (t : ℂ)))) 0 = _ at hm
  rw [hm]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  rw [hy1, hy2, hw1, hw2]
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  dsimp only [g₁, g₂, γ]; push_cast; ring

private lemma pair_step_dir {g12 s α β : ℝ} {p c γ dw ws : ℂ}
    (hs : s = 1 ∨ s = -1) (hg0 : 0 ≤ g12) (hg1 : g12 ≤ 1) (hp : ‖p‖ ≤ 1) (hγ : ‖γ‖ = 1)
    (hws : ws = if s = 1 then (g12 : ℂ) * γ else (g12 : ℂ) * starRingEnd ℂ γ)
    (hdw : dw = if s = 1 then ((α : ℂ) + Complex.I * (β : ℂ)) * γ else ((α : ℂ) - Complex.I * (β : ℂ)) * starRingEnd ℂ γ) :
    ‖ws * c + p * dw‖ ^ 2 - ‖c‖ ^ 2 ≤
      α ^ 2 + β ^ 2 + 2 * g12 * |α| * ‖c‖ + 2 * s * ((starRingEnd ℂ p * c).im * (g12 * β)) := by
  have hnw : ‖ws‖ = g12 := by
    rw [hws]; rcases hs with rfl | rfl
    · rw [ite_eq_left rfl, norm_mul, Complex.norm_of_nonneg hg0, hγ, mul_one]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      rw [ite_eq_right hne, norm_mul, Complex.norm_of_nonneg hg0, Complex.norm_conj, hγ, mul_one]
  have hdw_n : ‖dw‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [hdw]; rcases hs with rfl | rfl
    · rw [ite_eq_left rfl, norm_mul, hγ, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      rw [ite_eq_right hne, norm_mul, Complex.norm_conj, hγ, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hexp : ‖ws * c + p * dw‖ ^ 2 =
      ‖ws‖ ^ 2 * ‖c‖ ^ 2 + ‖p‖ ^ 2 * ‖dw‖ ^ 2 + 2 * (starRingEnd ℂ p * c * (ws * starRingEnd ℂ dw)).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hprod : ws * starRingEnd ℂ dw = ((g12 * α : ℝ) : ℂ) - Complex.I * ((s * (g12 * β) : ℝ) : ℂ) := by
    rw [hws, hdw]; rcases hs with rfl | rfl
    · simp only [↓reduceIte, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
      have hgg : γ * starRingEnd ℂ γ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ]; norm_num
      calc (g12 : ℂ) * γ * (((α : ℂ) + -Complex.I * (β : ℂ)) * starRingEnd ℂ γ)
          = (g12 : ℂ) * ((α : ℂ) - Complex.I * (β : ℂ)) * (γ * starRingEnd ℂ γ) := by ring
        _ = _ := by rw [hgg]; push_cast; ring
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [ite_eq_right hne, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
      have hgg : starRingEnd ℂ γ * γ = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ]; norm_num
      calc (g12 : ℂ) * starRingEnd ℂ γ * (((α : ℂ) - -Complex.I * (β : ℂ)) * γ)
          = (g12 : ℂ) * ((α : ℂ) + Complex.I * (β : ℂ)) * (starRingEnd ℂ γ * γ) := by ring
        _ = _ := by rw [hgg]; push_cast; ring
  have hre_id : (starRingEnd ℂ p * c * (ws * starRingEnd ℂ dw)).re =
      g12 * α * (starRingEnd ℂ p * c).re + s * ((starRingEnd ℂ p * c).im * (g12 * β)) := by
    rw [hprod]; simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hws_le : ‖ws‖ ^ 2 ≤ 1 := by rw [hnw]; nlinarith only [hg0, hg1]
  have hp_le : ‖p‖ ^ 2 ≤ 1 := by nlinarith only [hp, norm_nonneg p]
  have hcr_bd : g12 * α * (starRingEnd ℂ p * c).re ≤ g12 * |α| * ‖c‖ := by
    have hcs : |(starRingEnd ℂ p * c).re| ≤ ‖c‖ :=
      (Complex.abs_re_le_norm _).trans <| by rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg c) hp
    calc g12 * α * (starRingEnd ℂ p * c).re
        ≤ |g12 * α * (starRingEnd ℂ p * c).re| := le_abs_self _
      _ = g12 * |α| * |(starRingEnd ℂ p * c).re| := by rw [abs_mul, abs_mul, abs_of_nonneg hg0]
      _ ≤ g12 * |α| * ‖c‖ := mul_le_mul_of_nonneg_left hcs (by positivity)
  rw [hexp, hdw_n, hre_id]
  nlinarith only [hws_le, hp_le, hcr_bd, sq_nonneg ‖c‖, sq_nonneg α, sq_nonneg β]

private lemma integrableOn_inv_norm_four_ext (x : ℂ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => (‖z - x‖ ^ 4)⁻¹) {z : ℂ | R ≤ ‖z - x‖} := by
  let E2 : Set ℂ := {z : ℂ | R ≤ ‖z - x‖}
  have hE2_m : MeasurableSet E2 := (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hpol := Complex.lintegral_comp_polarCoord_symm
    (f := fun w : ℂ => ‖E2.indicator (fun z : ℂ => (‖z - x‖ ^ 4)⁻¹) (x + w)‖ₑ)
  have hval : ∫⁻ w : ℂ, ‖E2.indicator (fun z : ℂ => (‖z - x‖ ^ 4)⁻¹) (x + w)‖ₑ < ⊤ := by
    rw [← hpol]
    have hle : ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 *
        ‖E2.indicator (fun z : ℂ => (‖z - x‖ ^ 4)⁻¹) (x + Complex.polarCoord.symm p)‖ₑ ≤
        ∫⁻ p in Set.Ioi (R / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (p.1 ^ 3)⁻¹ := by
      have hm_ind : Measurable (fun p : ℝ × ℝ => (Set.Ioi (R / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ 3)⁻¹) p) :=
        Measurable.indicator ((measurable_fst.pow_const 3).inv.ennreal_ofReal) (measurableSet_Ioi.prod measurableSet_Ioo)
      calc _ ≤ ∫⁻ p in Complex.polarCoord.target, (Set.Ioi (R / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
              (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ 3)⁻¹) p := by
            refine setLIntegral_mono hm_ind fun p hp => ?_
            have hp1 : 0 < p.1 := hp.1
            have hn : ‖x + Complex.polarCoord.symm p - x‖ = p.1 := by
              rw [add_sub_cancel_left]; simp [Complex.polarCoord_symm_apply, abs_of_pos hp1]
            by_cases hm' : R ≤ p.1
            · have hgt : R / 2 < p.1 := by linarith only [hm', hR]
              rw [Set.indicator_of_mem (show x + Complex.polarCoord.symm p ∈ E2 by simp only [E2, Set.mem_ofPred_eq, hn]; exact hm'),
                  Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul hp1.le,
                  Set.indicator_of_mem (show p ∈ Set.Ioi (R / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi from ⟨hgt, hp.2⟩), hn]
              exact le_of_eq (congrArg ENNReal.ofReal (by field_simp [hp1.ne']))
            · rw [Set.indicator_of_notMem (show x + Complex.polarCoord.symm p ∉ E2 by simp only [E2, Set.mem_ofPred_eq, hn]; exact hm'),
                  eNorm_zero, mul_zero]; exact zero_le
        _ ≤ ∫⁻ p : ℝ × ℝ, (Set.Ioi (R / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
              (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ 3)⁻¹) p := setLIntegral_le_lintegral _ _
        _ = _ := lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo) _
    have hfin_r : ∫⁻ r in Set.Ioi (R / 2), ENNReal.ofReal (r ^ 3)⁻¹ < ⊤ := by
      have hi := integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (c := R / 2) (by norm_num) (half_pos hR)
      have heq : ∫⁻ r in Set.Ioi (R / 2), ENNReal.ofReal (r ^ 3)⁻¹ =
          ∫⁻ r in Set.Ioi (R / 2), ‖r ^ (-3 : ℝ)‖ₑ :=
        setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
          have hrp : 0 < r := lt_trans (half_pos hR) hr
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hrp.le _), Real.rpow_neg hrp.le,
              show (r : ℝ) ^ (3 : ℝ) = r ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast r 3]
      rw [heq]; exact hi.hasFiniteIntegral
    have hprod_eq : ∫⁻ p in Set.Ioi (R / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (p.1 ^ 3)⁻¹ =
        (∫⁻ r in Set.Ioi (R / 2), ENNReal.ofReal (r ^ 3)⁻¹) * volume (Set.Ioo (-Real.pi) Real.pi) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · simp_rw [lintegral_const, Measure.restrict_apply_univ]
        exact lintegral_mul_const _ (by measurability)
      · exact (by measurability : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 3)⁻¹).aemeasurable
    exact lt_of_le_of_lt (hle.trans_eq hprod_eq)
      (ENNReal.mul_lt_top hfin_r (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  exact (integrable_indicator_iff hE2_m).mp
    ⟨(Measurable.indicator ((measurable_id.sub measurable_const).norm.pow_const 4).inv hE2_m).aestronglyMeasurable,
     by rwa [HasFiniteIntegral, ← MeasureTheory.lintegral_add_left_eq_self _ x]⟩

open scoped Classical in
/-- `MQ2` upper bound on magnetic field oscillation:
    `|B U x - B U y| ≤ log(2 + K ‖x - y‖) + C` for all `x, y ∈ closure Ω` given `‖D_A P‖_∞ ≤ C_g K`. -/
private lemma mq2_cross_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C_g C_r K h : ℝ}
    (hCg : 0 < C_g) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    (hK_pos : 0 < K) {U : GeoFreeBdy.Field} (hm : hMin Ω K h U)
    {x y : ℂ} (hd : 4 / K < ‖x - y‖)
    (hYlip : ∀ z w : ℂ, |(if z ∈ Ω then B U z - h else 0) - (if w ∈ Ω then B U w - h else 0)| ≤ C_g * K * ‖z - w‖)
    (hYc : Continuous (fun z => if z ∈ Ω then B U z - h else 0))
    (hYext_x : (if x ∈ Ω then B U x - h else 0) = B U x - h)
    (hYext_y : (if y ∈ Ω then B U y - h else 0) = B U y - h)
    (hge_y_on_B1 : ∀ z ∈ Metric.closedBall x (1 / K), 3 / K ≤ ‖z - y‖)
    (hge_x_on_B2 : ∀ z ∈ Metric.closedBall y (1 / K), 3 / K ≤ ‖z - x‖)
    (hpair_cd : ∀ (a : ℂ) (f : ℂ → ℝ), (∀ z : ℂ, z ≠ a → ContDiffAt ℝ smTop f z) →
      ContDiff ℝ smTop (fun z => coreCut K a z ^ 2 * f z))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let g₁ : ℂ → ℝ := coreCut K x
    let g₂ : ℂ → ℝ := coreCut K y
    let v₁ : ℂ → ℝ := fun z => g₁ z ^ 2 * g₂ z ^ 2 * (etaX x z - etaX y z)
    let v₂ : ℂ → ℝ := fun z => g₁ z ^ 2 * g₂ z ^ 2 * (etaY x z - etaY y z)
    ContDiff ℝ smTop v₁ → ContDiff ℝ smTop v₂ →
    s * ∫ z in Ω, (((starRingEnd ℂ) (U.1 z) * covX U z).im * v₁ z + ((starRingEnd ℂ) (U.1 z) * covY U z).im * v₂ z) ≤
      2 * Real.pi * (s * (B U x - B U y)) + 4 * Real.pi * C_g + 12 * Real.pi * C_r * C_g := by
  intro g₁ g₂ v₁ v₂ hv₁_cd hv₂_cd
  let Yext : ℂ → ℝ := fun z => if z ∈ Ω then B U z - h else 0
  rw [ibp_vortex_cross hΩ hK_pos hm hv₁_cd hv₂_cd]
  let ρ₁ : ℂ → ℝ := fun z => 2 * g₁ z * (dx g₁ z * etaY x z - dy g₁ z * etaX x z)
  let ρ₂ : ℂ → ℝ := fun z => 2 * g₂ z * (dx g₂ z * etaY y z - dy g₂ z * etaX y z)
  let rem₁ : ℂ → ℝ := fun z => 2 * g₁ z * (dx g₁ z * etaY y z - dy g₁ z * etaX y z)
  let rem₂ : ℂ → ℝ := fun z => 2 * g₂ z * (dx g₂ z * etaY x z - dy g₂ z * etaX x z)
  have hdiv_split : ∀ z, dx v₂ z - dy v₁ z = ρ₁ z - ρ₂ z - rem₁ z + rem₂ z := by
    have hd_x_of : ∀ (f : ℂ → ℝ) (z : ℂ), ContDiffAt ℝ smTop f z →
        DifferentiableAt ℝ (fun t : ℝ => f (z + (t : ℂ))) 0 := fun f z hf =>
      have hg : ContDiffAt ℝ smTop (fun t : ℝ => z + (t : ℂ)) 0 :=
        (contDiff_const.add Complex.ofRealCLM.contDiff).contDiffAt
      have hf' : ContDiffAt ℝ smTop f ((fun t : ℝ => z + (t : ℂ)) 0) := by
        simpa only [Complex.ofReal_zero, add_zero] using hf
      (hf'.comp (0 : ℝ) hg).differentiableAt smTop_ne_zero
    have hd_y_of : ∀ (f : ℂ → ℝ) (z : ℂ), ContDiffAt ℝ smTop f z →
        DifferentiableAt ℝ (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0 := fun f z hf =>
      have hg : ContDiffAt ℝ smTop (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
        (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
      have hf' : ContDiffAt ℝ smTop f ((fun t : ℝ => z + Complex.I * (t : ℂ)) 0) := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hf
      (hf'.comp (0 : ℝ) hg).differentiableAt smTop_ne_zero
    have hcurl_prod : ∀ (a b : ℂ), ∀ z, z ≠ b →
        dx (fun w => coreCut K a w ^ 2 * etaY b w) z - dy (fun w => coreCut K a w ^ 2 * etaX b w) z =
          2 * coreCut K a z * (dx (coreCut K a) z * etaY b z - dy (coreCut K a) z * etaX b z) := fun a b z hne => by
      have hd1x : HasDerivAt (fun t : ℝ => coreCut K a (z + (t : ℂ)) ^ 2) (2 * coreCut K a z * dx (coreCut K a) z) 0 :=
        ((hasDerivAt_x_comp ((contDiff_coreCut hK_pos a).differentiable smTop_ne_zero z)).congr_deriv
          (dx_eq_fderiv ((contDiff_coreCut hK_pos a).differentiable smTop_ne_zero z)).symm).pow 2 |>.congr_deriv (by
            change ((2 : ℕ) : ℝ) * coreCut K a (z + ((0 : ℝ) : ℂ)) ^ 1 * dx (coreCut K a) z = _; simp)
      have hd2x := (hd_x_of (etaY b) z (contDiffAt_etaY_of_ne hne)).hasDerivAt
      have hd1y : HasDerivAt (fun t : ℝ => coreCut K a (z + Complex.I * (t : ℂ)) ^ 2) (2 * coreCut K a z * dy (coreCut K a) z) 0 :=
        ((hasDerivAt_y_comp ((contDiff_coreCut hK_pos a).differentiable smTop_ne_zero z)).congr_deriv
          (dy_eq_fderiv ((contDiff_coreCut hK_pos a).differentiable smTop_ne_zero z)).symm).pow 2 |>.congr_deriv (by
            change ((2 : ℕ) : ℝ) * coreCut K a (z + Complex.I * ((0 : ℝ) : ℂ)) ^ 1 * dy (coreCut K a) z = _; simp)
      have hd2y := (hd_y_of (etaX b) z (contDiffAt_etaX_of_ne hne)).hasDerivAt
      have h1' : dx (fun w => coreCut K a w ^ 2 * etaY b w) z =
          2 * coreCut K a z * dx (coreCut K a) z * etaY b z + coreCut K a z ^ 2 * dx (etaY b) z := by
        dsimp only [dx]; exact (hd1x.mul hd2x).deriv.trans (by simp only [Complex.ofReal_zero, add_zero]; rfl)
      have h2' : dy (fun w => coreCut K a w ^ 2 * etaX b w) z =
          2 * coreCut K a z * dy (coreCut K a) z * etaX b z + coreCut K a z ^ 2 * dy (etaX b) z := by
        dsimp only [dy]; exact (hd1y.mul hd2y).deriv.trans (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; rfl)
      rw [h1', h2']; linear_combination coreCut K a z ^ 2 * eta_curl_zero b z hne
    have hcurl_self : ∀ (a : ℂ) z,
        dx (fun w => coreCut K a w ^ 2 * etaY a w) z - dy (fun w => coreCut K a w ^ 2 * etaX a w) z =
          2 * coreCut K a z * (dx (coreCut K a) z * etaY a z - dy (coreCut K a) z * etaX a z) := fun a z => by
      have h := div_coreCut_sq_eta hK_pos a z; dsimp only at h; rw [h]
      split_ifs with hz'
      · subst hz'; simp [coreCut_zero_of_le hK_pos z z (by simp; positivity)]
      · rfl
    have htx : ∀ z : ℂ, Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := fun z => by
      have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have hty : ∀ z : ℂ, Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := fun z => by
      have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    intro z
    by_cases hb1 : z ∈ Metric.closedBall x (1 / K)
    · have hzy : 3 / K ≤ ‖z - y‖ := hge_y_on_B1 z hb1
      have hne_y : z ≠ y := fun h => by rw [h, sub_self, norm_zero] at hzy; linarith only [hzy, show (0 : ℝ) < 3 / K by positivity]
      have hopen : ∀ᶠ w in 𝓝 z, 1 / K < ‖w - y‖ :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / K)) fun w hw => by
          have hwz : ‖w - z‖ < 1 / K := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have ht : ‖z - y‖ ≤ ‖w - y‖ + ‖w - z‖ := by
            calc ‖z - y‖ = ‖(w - y) - (w - z)‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          linarith only [hzy, hwz, ht, show 3 / K = 3 * (1 / K) by ring, show (0 : ℝ) < 1 / K by positivity]
      have hlt2 : 1 / K < ‖z - y‖ := by
        linarith only [hzy, show 3 / K = 3 * (1 / K) by ring, show (0 : ℝ) < 1 / K by positivity]
      obtain ⟨d2x, d2y⟩ := coreCut_d_zero_of_gt hK_pos y z hlt2
      have hev_v1 : v₁ =ᶠ[𝓝 z] fun w => g₁ w ^ 2 * etaX x w - g₁ w ^ 2 * etaX y w :=
        hopen.mono fun w hw => by simp [v₁, g₂, coreCut_one_of_ge hK_pos y w hw.le]; ring
      have hev_v2 : v₂ =ᶠ[𝓝 z] fun w => g₁ w ^ 2 * etaY x w - g₁ w ^ 2 * etaY y w :=
        hopen.mono fun w hw => by simp [v₂, g₂, coreCut_one_of_ge hK_pos y w hw.le]; ring
      have hdx_v2 : dx v₂ z = dx (fun w => g₁ w ^ 2 * etaY x w) z - dx (fun w => g₁ w ^ 2 * etaY y w) z := by
        have h1 : dx v₂ z = dx (fun w => g₁ w ^ 2 * etaY x w - g₁ w ^ 2 * etaY y w) z := by
          dsimp only [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_v2 (htx z))
        rw [h1]; dsimp only [dx]
        exact ((hd_x_of _ z (hpair_cd x (etaY x) fun _ => contDiffAt_etaY_of_ne).contDiffAt).hasDerivAt.sub
          (hd_x_of _ z (((contDiff_coreCut hK_pos x).pow 2).contDiffAt.mul (contDiffAt_etaY_of_ne hne_y))).hasDerivAt).deriv
      have hdy_v1 : dy v₁ z = dy (fun w => g₁ w ^ 2 * etaX x w) z - dy (fun w => g₁ w ^ 2 * etaX y w) z := by
        have h1 : dy v₁ z = dy (fun w => g₁ w ^ 2 * etaX x w - g₁ w ^ 2 * etaX y w) z := by
          dsimp only [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_v1 (hty z))
        rw [h1]; dsimp only [dy]
        exact ((hd_y_of _ z (hpair_cd x (etaX x) fun _ => contDiffAt_etaX_of_ne).contDiffAt).hasDerivAt.sub
          (hd_y_of _ z (((contDiff_coreCut hK_pos x).pow 2).contDiffAt.mul (contDiffAt_etaX_of_ne hne_y))).hasDerivAt).deriv
      rw [hdx_v2, hdy_v1]; dsimp only [ρ₁, ρ₂, rem₁, rem₂, g₁, g₂]
      rw [d2x, d2y]; ring_nf
      linarith only [hcurl_self x z, hcurl_prod x y z hne_y]
    · by_cases hb2 : z ∈ Metric.closedBall y (1 / K)
      · have hzx : 3 / K ≤ ‖z - x‖ := hge_x_on_B2 z hb2
        have hne_x : z ≠ x := fun h => by rw [h, sub_self, norm_zero] at hzx; linarith only [hzx, show (0 : ℝ) < 3 / K by positivity]
        have hopen : ∀ᶠ w in 𝓝 z, 1 / K < ‖w - x‖ :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / K)) fun w hw => by
            have hwz : ‖w - z‖ < 1 / K := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            have ht : ‖z - x‖ ≤ ‖w - x‖ + ‖w - z‖ := by
              calc ‖z - x‖ = ‖(w - x) - (w - z)‖ := by congr 1; ring
                _ ≤ _ := norm_sub_le _ _
            linarith only [hzx, hwz, ht, show 3 / K = 3 * (1 / K) by ring, show (0 : ℝ) < 1 / K by positivity]
        have hlt1 : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb1)
        obtain ⟨d1x, d1y⟩ := coreCut_d_zero_of_gt hK_pos x z hlt1
        have hev_v1 : v₁ =ᶠ[𝓝 z] fun w => g₂ w ^ 2 * etaX x w - g₂ w ^ 2 * etaX y w :=
          hopen.mono fun w hw => by simp [v₁, g₁, coreCut_one_of_ge hK_pos x w hw.le]; ring
        have hev_v2 : v₂ =ᶠ[𝓝 z] fun w => g₂ w ^ 2 * etaY x w - g₂ w ^ 2 * etaY y w :=
          hopen.mono fun w hw => by simp [v₂, g₁, coreCut_one_of_ge hK_pos x w hw.le]; ring
        have hdx_v2 : dx v₂ z = dx (fun w => g₂ w ^ 2 * etaY x w) z - dx (fun w => g₂ w ^ 2 * etaY y w) z := by
          have h1 : dx v₂ z = dx (fun w => g₂ w ^ 2 * etaY x w - g₂ w ^ 2 * etaY y w) z := by
            dsimp only [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_v2 (htx z))
          rw [h1]; dsimp only [dx]
          exact ((hd_x_of _ z (((contDiff_coreCut hK_pos y).pow 2).contDiffAt.mul (contDiffAt_etaY_of_ne hne_x))).hasDerivAt.sub
            (hd_x_of _ z (hpair_cd y (etaY y) fun _ => contDiffAt_etaY_of_ne).contDiffAt).hasDerivAt).deriv
        have hdy_v1 : dy v₁ z = dy (fun w => g₂ w ^ 2 * etaX x w) z - dy (fun w => g₂ w ^ 2 * etaX y w) z := by
          have h1 : dy v₁ z = dy (fun w => g₂ w ^ 2 * etaX x w - g₂ w ^ 2 * etaX y w) z := by
            dsimp only [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_v1 (hty z))
          rw [h1]; dsimp only [dy]
          exact ((hd_y_of _ z (((contDiff_coreCut hK_pos y).pow 2).contDiffAt.mul (contDiffAt_etaX_of_ne hne_x))).hasDerivAt.sub
            (hd_y_of _ z (hpair_cd y (etaX y) fun _ => contDiffAt_etaX_of_ne).contDiffAt).hasDerivAt).deriv
        rw [hdx_v2, hdy_v1]; dsimp only [ρ₁, ρ₂, rem₁, rem₂, g₁, g₂]
        rw [d1x, d1y]; ring_nf
        linarith only [hcurl_self y z, hcurl_prod y x z hne_x]
      · have hlt1 : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb1)
        have hlt2 : 1 / K < ‖z - y‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb2)
        obtain ⟨d1x, d1y⟩ := coreCut_d_zero_of_gt hK_pos x z hlt1
        obtain ⟨d2x, d2y⟩ := coreCut_d_zero_of_gt hK_pos y z hlt2
        have hne_x : z ≠ x := fun h => by rw [h, sub_self, norm_zero] at hlt1; linarith only [hlt1, show (0 : ℝ) < 1 / K by positivity]
        have hne_y : z ≠ y := fun h => by rw [h, sub_self, norm_zero] at hlt2; linarith only [hlt2, show (0 : ℝ) < 1 / K by positivity]
        have hopen : ∀ᶠ w in 𝓝 z, 1 / K < ‖w - x‖ ∧ 1 / K < ‖w - y‖ :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds z (lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2))) fun w hw => by
            have hwz : ‖w - z‖ < min (‖z - x‖ - 1 / K) (‖z - y‖ - 1 / K) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            have tx : ‖z - x‖ ≤ ‖w - x‖ + ‖w - z‖ := by
              calc ‖z - x‖ = ‖(w - x) - (w - z)‖ := by congr 1; ring
                _ ≤ _ := norm_sub_le _ _
            have ty : ‖z - y‖ ≤ ‖w - y‖ + ‖w - z‖ := by
              calc ‖z - y‖ = ‖(w - y) - (w - z)‖ := by congr 1; ring
                _ ≤ _ := norm_sub_le _ _
            exact ⟨by linarith only [hwz, min_le_left (‖z - x‖ - 1 / K) (‖z - y‖ - 1 / K), tx],
              by linarith only [hwz, min_le_right (‖z - x‖ - 1 / K) (‖z - y‖ - 1 / K), ty]⟩
        have hev_v1 : v₁ =ᶠ[𝓝 z] fun w => etaX x w - etaX y w := hopen.mono fun w hw => by
          simp [v₁, g₁, g₂, coreCut_one_of_ge hK_pos x w hw.1.le, coreCut_one_of_ge hK_pos y w hw.2.le]
        have hev_v2 : v₂ =ᶠ[𝓝 z] fun w => etaY x w - etaY y w := hopen.mono fun w hw => by
          simp [v₂, g₁, g₂, coreCut_one_of_ge hK_pos x w hw.1.le, coreCut_one_of_ge hK_pos y w hw.2.le]
        have hdx_v2 : dx v₂ z = dx (etaY x) z - dx (etaY y) z := by
          have h1 : dx v₂ z = dx (fun w => etaY x w - etaY y w) z := by
            dsimp only [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_v2 (htx z))
          rw [h1]; dsimp only [dx]
          exact ((hd_x_of _ z (contDiffAt_etaY_of_ne hne_x)).hasDerivAt.sub
            (hd_x_of _ z (contDiffAt_etaY_of_ne hne_y)).hasDerivAt).deriv
        have hdy_v1 : dy v₁ z = dy (etaX x) z - dy (etaX y) z := by
          have h1 : dy v₁ z = dy (fun w => etaX x w - etaX y w) z := by
            dsimp only [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_v1 (hty z))
          rw [h1]; dsimp only [dy]
          exact ((hd_y_of _ z (contDiffAt_etaX_of_ne hne_x)).hasDerivAt.sub
            (hd_y_of _ z (contDiffAt_etaX_of_ne hne_y)).hasDerivAt).deriv
        rw [hdx_v2, hdy_v1]; dsimp only [ρ₁, ρ₂, rem₁, rem₂, g₁, g₂]
        rw [d1x, d1y, d2x, d2y]; ring_nf
        linarith only [eta_curl_zero x z hne_x, eta_curl_zero y z hne_y]
  -- Helper to bound `s * ∫ Yext * ρ_a` and `|∫ Yext * rem_a|`!
  have hρ_bd : ∀ (a : ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      let ρa : ℂ → ℝ := fun z => 2 * coreCut K a z * (dx (coreCut K a) z * etaY a z - dy (coreCut K a) z * etaX a z)
      Integrable (fun z => Yext z * ρa z) ∧
      σ * ∫ z : ℂ, Yext z * ρa z ≤ 2 * Real.pi * (σ * Yext a) + 2 * Real.pi * C_g := fun a σ hσ => by
    intro ρa
    have hdiv_a : ∀ z, ρa z = dx (fun w => coreCut K a w ^ 2 * etaY a w) z - dy (fun w => coreCut K a w ^ 2 * etaX a w) z := fun z => by
      have h := div_coreCut_sq_eta hK_pos a z; dsimp only at h; rw [h]
      split_ifs with hz'
      · subst hz'; simp [ρa, coreCut_zero_of_le hK_pos z z (by simp; positivity)]
      · rfl
    have hρ_supp : ∀ z, z ∉ Metric.closedBall a (1 / K) → ρa z = 0 := fun z hz => by
      obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos a z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
      simp [ρa, d1, d2]
    have hρ_cd : ContDiff ℝ smTop ρa := by
      have heq : ρa = fun z => dx (fun w => coreCut K a w ^ 2 * etaY a w) z - dy (fun w => coreCut K a w ^ 2 * etaX a w) z := funext hdiv_a
      rw [heq]; exact (contDiff_dx (hpair_cd a (etaY a) fun _ => contDiffAt_etaY_of_ne)).sub (contDiff_dy (hpair_cd a (etaX a) fun _ => contDiffAt_etaX_of_ne))
    have hρ_cs : HasCompactSupport ρa := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a (1 / K)) fun z hz => by
      by_contra hb; exact hz (hρ_supp z hb)
    have hρ_i : Integrable ρa := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
    have hρ_nn : ∀ z, 0 ≤ ρa z := fun z => coreCut_curl_eta_nonneg hK_pos a z
    have hρ_tot : ∫ z : ℂ, ρa z = 2 * Real.pi := by
      simp_rw [hdiv_a]; exact integral_div_coreCut_sq_eta hK_pos a
    have hYρ_i : Integrable (fun z => Yext z * ρa z) :=
      (hYc.mul hρ_cd.continuous).integrable_of_hasCompactSupport hρ_cs.mul_left
    refine ⟨hYρ_i, ?_⟩
    rw [← integral_const_mul]
    calc ∫ z : ℂ, σ * (Yext z * ρa z)
        ≤ ∫ z : ℂ, (σ * (Yext a * ρa z) + C_g * ρa z) :=
          integral_mono (hYρ_i.const_mul σ) (((hρ_i.const_mul (Yext a)).const_mul σ).add (hρ_i.const_mul C_g)) fun z => by
            by_cases hb : z ∈ Metric.closedBall a (1 / K)
            · have hdiff : |Yext z - Yext a| ≤ C_g := by
                calc |Yext z - Yext a| ≤ C_g * K * ‖z - a‖ := hYlip z a
                  _ ≤ C_g * K * (1 / K) := mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb) (by positivity)
                  _ = C_g := by field_simp [hK_pos.ne']
              have h1 : σ * (Yext z - Yext a) ≤ C_g := by
                rcases hσ with rfl | rfl <;> linarith only [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2]
              linarith only [mul_le_mul_of_nonneg_right h1 (hρ_nn z)]
            · simp [hρ_supp z hb]
      _ = (σ * Yext a + C_g) * ∫ z : ℂ, ρa z := by
          rw [integral_add ((hρ_i.const_mul (Yext a)).const_mul σ) (hρ_i.const_mul C_g),
              integral_const_mul, integral_const_mul, integral_const_mul]; ring
      _ = 2 * Real.pi * (σ * Yext a) + 2 * Real.pi * C_g := by rw [hρ_tot]; ring
  have hrem_bd : ∀ (a b : ℂ), 4 / K < ‖a - b‖ →
      let rem : ℂ → ℝ := fun z => 2 * coreCut K a z * (dx (coreCut K a) z * etaY b z - dy (coreCut K a) z * etaX b z)
      Integrable (fun z => Yext z * rem z) ∧ |∫ z : ℂ, Yext z * rem z| ≤ 6 * Real.pi * C_r * C_g := fun a b hab => by
    intro rem
    have hrem_supp : ∀ z, z ∉ Metric.closedBall a (1 / K) → rem z = 0 := fun z hz => by
      obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos a z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
      simp [rem, d1, d2]
    have hrem_cd : ContDiff ℝ smTop rem := contDiff_iff_contDiffAt.mpr fun z => by
      by_cases hb : z ∈ Metric.closedBall a (1 / K)
      · have h1 : ‖z - a‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
        have ht : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
          calc ‖a - b‖ = ‖(z - b) - (z - a)‖ := by congr 1; ring
            _ ≤ ‖z - b‖ + ‖z - a‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        have hne_b : z ≠ b := fun h => by
          rw [h, norm_sub_rev b a] at h1
          linarith only [hab, h1, show 4 / K = 4 * (1 / K) by ring, show (0 : ℝ) < 1 / K by positivity]
        exact (contDiff_const.mul (contDiff_coreCut hK_pos a)).contDiffAt.mul
          (((contDiff_dx (contDiff_coreCut hK_pos a)).contDiffAt.mul (contDiffAt_etaY_of_ne hne_b)).sub
           ((contDiff_dy (contDiff_coreCut hK_pos a)).contDiffAt.mul (contDiffAt_etaX_of_ne hne_b)))
      · have hlt : 1 / K < ‖z - a‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)
        have hev : rem =ᶠ[𝓝 z] fun _ => 0 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds z (sub_pos.mpr hlt)) fun w hw => by
            have hwz : ‖w - z‖ < ‖z - a‖ - 1 / K := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            have ht : ‖z - a‖ ≤ ‖w - a‖ + ‖w - z‖ := by
              calc ‖z - a‖ = ‖(w - a) - (w - z)‖ := by congr 1; ring
                _ ≤ _ := norm_sub_le _ _
            obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos a w (by linarith only [hwz, ht])
            simp [rem, d1, d2]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hrem_cs : HasCompactSupport rem := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a (1 / K)) fun z hz => by
      by_contra hb; exact hz (hrem_supp z hb)
    have hrem_i : Integrable rem := hrem_cd.continuous.integrable_of_hasCompactSupport hrem_cs
    have hYr_i : Integrable (fun z => Yext z * rem z) := (hYc.mul hrem_cd.continuous).integrable_of_hasCompactSupport hrem_cs.mul_left
    have hzero : ∫ z : ℂ, rem z = 0 := integral_curl_rem_zero hK_pos hab
    have hsub_eq : ∫ z : ℂ, Yext z * rem z = ∫ z : ℂ, (Yext z - Yext a) * rem z := by
      have heq_f : (fun z => (Yext z - Yext a) * rem z) = fun z => Yext z * rem z - Yext a * rem z := funext fun z => by ring
      rw [heq_f, integral_sub hYr_i (hrem_i.const_mul (Yext a)), integral_const_mul, hzero, mul_zero, sub_zero]
    have hdom_i : Integrable ((Metric.closedBall a (1 / K)).indicator fun _ => 6 * C_r * C_g * K ^ 2) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := a) (r := 1 / K)).ne)
    have hvol_a : (volume (Metric.closedBall a (1 / K))).toReal = Real.pi / K ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / K), ENNReal.coe_toReal]
      change (1 / K) ^ 2 * Real.pi = Real.pi / K ^ 2; field_simp [hK_pos.ne']
    refine ⟨hYr_i, ?_⟩
    rw [hsub_eq]
    calc |∫ z : ℂ, (Yext z - Yext a) * rem z|
        ≤ ∫ z : ℂ, |(Yext z - Yext a) * rem z| := by rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Real.norm_eq_abs])
      _ ≤ ∫ z : ℂ, (Metric.closedBall a (1 / K)).indicator (fun _ => 6 * C_r * C_g * K ^ 2) z := by
          refine integral_mono (((hYr_i.sub (hrem_i.const_mul (Yext a))).congr (Filter.Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)).abs) hdom_i fun z => ?_
          by_cases hb : z ∈ Metric.closedBall a (1 / K)
          · rw [Set.indicator_of_mem hb, abs_mul]
            have hza : ‖z - a‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
            have hdy_bd : |Yext z - Yext a| ≤ C_g := by
              calc |Yext z - Yext a| ≤ C_g * K * ‖z - a‖ := hYlip z a
                _ ≤ C_g * K * (1 / K) := mul_le_mul_of_nonneg_left hza (by positivity)
                _ = C_g := by field_simp [hK_pos.ne']
            have hzb : 3 / K ≤ ‖z - b‖ := by
              have ht : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
                calc ‖a - b‖ = ‖(z - b) - (z - a)‖ := by congr 1; ring
                  _ ≤ ‖z - b‖ + ‖z - a‖ := norm_sub_le _ _
                  _ = _ := add_comm _ _
              linarith only [hab, hza, ht, show 4 / K = 4 * (1 / K) by ring, show 3 / K = 3 * (1 / K) by ring]
            have hne_b : z ≠ b := fun h => by rw [h, sub_self, norm_zero] at hzb; linarith only [hzb, show (0 : ℝ) < 3 / K by positivity]
            obtain ⟨he1, he2⟩ := eta_abs_le_inv_norm b z hne_b
            have hinv_le : (‖z - b‖)⁻¹ ≤ K / 3 := (inv_le_iff_one_le_mul₀ (by linarith only [hzb, show (0 : ℝ) < 3 / K by positivity])).mpr (by
              have := mul_le_mul_of_nonneg_right hzb (by positivity : 0 ≤ K / 3)
              field_simp [hK_pos.ne'] at this; linarith only [this])
            obtain ⟨gd1, gd2⟩ := coreCut_grad_bound hK_pos hCr a z
            have hg_m := coreCut_mem_Icc K a z
            have hrem_abs : |rem z| ≤ 6 * C_r * K ^ 2 := by
              dsimp [rem]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hg_m.1]
              have hs1 : |dx (coreCut K a) z * etaY b z - dy (coreCut K a) z * etaX b z| ≤
                  4 * C_r * K * (K / 3) + 4 * C_r * K * (K / 3) := by
                have h0 := abs_sub (dx (coreCut K a) z * etaY b z) (dy (coreCut K a) z * etaX b z)
                rw [abs_mul, abs_mul] at h0
                exact h0.trans (add_le_add (mul_le_mul gd1 (he2.trans hinv_le) (abs_nonneg _) (by positivity))
                  (mul_le_mul gd2 (he1.trans hinv_le) (abs_nonneg _) (by positivity)))
              calc 2 * coreCut K a z * |dx (coreCut K a) z * etaY b z - dy (coreCut K a) z * etaX b z|
                  ≤ 2 * 1 * (4 * C_r * K * (K / 3) + 4 * C_r * K * (K / 3)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hg_m.2 (by norm_num)) hs1 (abs_nonneg _) (by norm_num)
                _ ≤ 6 * C_r * K ^ 2 := by nlinarith only [hCr_pos, sq_nonneg K]
            exact (mul_le_mul hdy_bd hrem_abs (abs_nonneg _) hCg.le).trans_eq (by ring)
          · rw [Set.indicator_of_notMem hb, hrem_supp z hb, mul_zero, abs_zero]
      _ = 6 * Real.pi * C_r * C_g := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real, hvol_a]; field_simp [hK_pos.ne']
  obtain ⟨hI1, hB1⟩ := hρ_bd x s hs
  obtain ⟨hI2, hB2⟩ := hρ_bd y (-s) (by rcases hs with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)])
  obtain ⟨hIr1, hBr1⟩ := hrem_bd x y hd
  obtain ⟨hIr2, hBr2⟩ := hrem_bd y x (by rwa [norm_sub_rev])
  have htot_eq : ∫ z in Ω, (B U z - h) * (dx v₂ z - dy v₁ z) =
      ∫ z : ℂ, Yext z * (ρ₁ z - ρ₂ z - rem₁ z + rem₂ z) := by
    have h1 : ∫ z in Ω, (B U z - h) * (dx v₂ z - dy v₁ z) =
        ∫ z in Ω, Yext z * (ρ₁ z - ρ₂ z - rem₁ z + rem₂ z) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by dsimp [Yext]; rw [ite_eq_left hz, hdiv_split z]
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have : Yext z = 0 := by dsimp [Yext]; exact ite_eq_right fun h => (hz h).elim
      rw [this, zero_mul]
  rw [htot_eq]
  have hrew : (∫ z : ℂ, Yext z * (ρ₁ z - ρ₂ z - rem₁ z + rem₂ z)) =
      (∫ z : ℂ, Yext z * ρ₁ z) - (∫ z : ℂ, Yext z * ρ₂ z) - (∫ z : ℂ, Yext z * rem₁ z) + (∫ z : ℂ, Yext z * rem₂ z) := by
    have h1 : (fun z => Yext z * (ρ₁ z - ρ₂ z - rem₁ z + rem₂ z)) =
        fun z => ((Yext z * ρ₁ z - Yext z * ρ₂ z) - Yext z * rem₁ z) + Yext z * rem₂ z := funext fun z => by ring
    have s1 := integral_add ((hI1.sub hI2).sub hIr1) hIr2
    have s2 := integral_sub (hI1.sub hI2) hIr1
    have s3 := integral_sub hI1 hI2
    dsimp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3
    rw [h1, s1, s2, s3]
  rw [hrew]
  have hs1 : -s * ∫ z : ℂ, Yext z * rem₁ z ≤ 6 * Real.pi * C_r * C_g := by
    rcases hs with rfl | rfl <;> linarith only [(abs_le.mp hBr1).1, (abs_le.mp hBr1).2]
  have hs2 : s * ∫ z : ℂ, Yext z * rem₂ z ≤ 6 * Real.pi * C_r * C_g := by
    rcases hs with rfl | rfl <;> linarith only [(abs_le.mp hBr2).1, (abs_le.mp hBr2).2]
  have hB1' : s * ∫ z : ℂ, Yext z * ρ₁ z ≤ 2 * Real.pi * (s * Yext x) + 2 * Real.pi * C_g := hB1
  have hB2' : -s * ∫ z : ℂ, Yext z * ρ₂ z ≤ 2 * Real.pi * (-s * Yext y) + 2 * Real.pi * C_g := hB2
  dsimp only [Yext] at hB1' hB2'
  rw [hYext_x] at hB1'
  rw [hYext_y] at hB2'
  linarith only [hB1', hB2', hs1, hs2]

open Classical in
lemma mq2_pair_diff {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {C_g C_r : ℝ} (hCg : 0 < C_g) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    {K h : ℝ} (hK : 1 ≤ K)
    {U : Field} (hm : hMin Ω K h U)
    (hgrad : ∀ z ∈ closure Ω, ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |B U x - B U y| ≤ Real.log (2 + K * ‖x - y‖) + (16 * C_r ^ 2 + 14 * C_r * C_g + 4 * C_g + 22) := by
  intro x hx y hy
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
      calc _ ≤ ‖starRingEnd ℂ (U.1 z) * covY U z‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖U.1 z‖ ^ 2 * ‖covY U z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covY U z‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hP1 z (subset_closure hz), norm_nonneg (U.1 z)]) (sq_nonneg _)
        _ = _ := one_mul _
    have h2 : (starRingEnd ℂ (U.1 z) * covX U z).im ^ 2 ≤ ‖covX U z‖ ^ 2 := by
      calc _ ≤ ‖starRingEnd ℂ (U.1 z) * covX U z‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖U.1 z‖ ^ 2 * ‖covX U z‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covX U z‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hP1 z (subset_closure hz), norm_nonneg (U.1 z)]) (sq_nonneg _)
        _ = _ := one_mul _
    linarith only [h1, h2, hgrad z (subset_closure hz)]
  let Yext : ℂ → ℝ := fun z => if z ∈ Ω then B U z - h else 0
  have hYlip := zero_ext_lipschitz hΩ.1 (by positivity : 0 ≤ C_g * K)
    ((contDiff_B hm.1).sub contDiff_const) hBfr hBgrad
  have hYc : Continuous Yext :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (C_g * K)) fun a b => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]; exact hYlip a b).continuous
  have hYext_eq : ∀ z ∈ closure Ω, Yext z = B U z - h := fun z hz => by
    by_cases hmem : z ∈ Ω
    · dsimp [Yext]; exact ite_eq_left hmem
    · have hfr : z ∈ frontier Ω := ⟨hz, fun h' => hmem (interior_subset h')⟩
      dsimp [Yext]; rw [ite_eq_right hmem, hBfr z hfr]
  have hYext_x := hYext_eq x hx
  have hYext_y := hYext_eq y hy
  by_cases hclose : ‖x - y‖ ≤ 4 / K
  · have hlip := hYlip x y
    change |Yext x - Yext y| ≤ _ at hlip
    rw [hYext_x, hYext_y, show (B U x - h) - (B U y - h) = B U x - B U y by ring] at hlip
    have h4 : C_g * K * ‖x - y‖ ≤ 4 * C_g := by
      calc C_g * K * ‖x - y‖ ≤ C_g * K * (4 / K) := mul_le_mul_of_nonneg_left hclose (by positivity)
        _ = 4 * C_g := by field_simp [hK_pos.ne']
    have hlog_nn : 0 ≤ Real.log (2 + K * ‖x - y‖) :=
      Real.log_nonneg (by nlinarith only [hK_pos, norm_nonneg (x - y)])
    nlinarith only [hlip, h4, hlog_nn, hCg, hCr_pos]
  have hd : 4 / K < ‖x - y‖ := lt_of_not_ge hclose
  let g₁ := coreCut K x
  let g₂ := coreCut K y
  let wBase : ℂ → ℂ := fun z => wPt K x z * starRingEnd ℂ (wPt K y z)
  have hwBase_cd : ContDiff ℝ smTop wBase :=
    (contDiff_wPt hK_pos x).mul (Complex.conjCLE.contDiff.comp (contDiff_wPt hK_pos y))
  have hsep : ∀ z : ℂ, z ∈ Metric.closedBall x (1 / K) → z ∉ Metric.closedBall y (1 / K) := fun z hz hzy => by
    have h1 : ‖z - x‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have h2 : ‖z - y‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzy
    have ht : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; ring
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
    linarith only [hd, h1, h2, ht, show (4 : ℝ) / K - 1 / K - 1 / K = 2 / K by ring, show (0 : ℝ) < 2 / K by positivity]
  have hge_y_on_B1 : ∀ z ∈ Metric.closedBall x (1 / K), 3 / K ≤ ‖z - y‖ := fun z hz => by
    have h1 : ‖z - x‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have ht : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; ring
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
    linarith only [hd, h1, ht, show (4 : ℝ) / K - 1 / K = 3 / K by ring]
  have hge_x_on_B2 : ∀ z ∈ Metric.closedBall y (1 / K), 3 / K ≤ ‖z - x‖ := fun z hz => by
    have h1 : ‖z - y‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have ht : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; ring
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
    linarith only [hd, h1, ht, show (4 : ℝ) / K - 1 / K = 3 / K by ring]
  have hsign : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      -2 * Real.pi * (s * (B U x - B U y)) ≤
        2 * Real.pi * Real.log (K * ‖x - y‖) +
          (32 * Real.pi * C_r ^ 2 + 28 * Real.pi * C_r * C_g + 4 * Real.pi * C_g + 42 * Real.pi + Real.pi / 2) := by
    intro s hs
    let w : ℂ → ℂ := fun z => if s = 1 then wBase z else starRingEnd ℂ (wBase z)
    have hw_cd : ContDiff ℝ smTop w := by
      rcases hs with rfl | rfl
      · simpa [w] using hwBase_cd
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        have hw' : w = fun z => Complex.conjCLE (wBase z) := funext fun z => by simp [w, hne]
        rw [hw']; exact Complex.conjCLE.contDiff.comp hwBase_cd
    let W : Field := (fun z => U.1 z * w z, U.2.1, U.2.2)
    have hW_ok : okS W := ⟨hm.1.1.mul hw_cd, hm.1.2.1, hm.1.2.2⟩
    have hmin_le : 0 ≤ hEnergy Ω K h W - hEnergy Ω K h U := sub_nonneg.mpr (hm.2 W hW_ok)
    have hId := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hm.1)
    have hWd := intOn_of_contOn_compact hΩ.2.2.1 (contOn_dens (hCoeffsOk Ω hK_pos h) hW_ok)
    have hdiff_eq : hEnergy Ω K h W - hEnergy Ω K h U = ∫ z in Ω, (hDens K h W z - hDens K h U z) := by
      dsimp [hEnergy, energy]; exact (MeasureTheory.integral_sub hWd hId).symm
    let v₁ : ℂ → ℝ := fun z => g₁ z ^ 2 * g₂ z ^ 2 * (etaX x z - etaX y z)
    let v₂ : ℂ → ℝ := fun z => g₁ z ^ 2 * g₂ z ^ 2 * (etaY x z - etaY y z)
    have hpair_cd : ∀ (a : ℂ) (f : ℂ → ℝ), (∀ z, z ≠ a → ContDiffAt ℝ smTop f z) →
        ContDiff ℝ smTop (fun z => coreCut K a z ^ 2 * f z) := fun a f hf =>
      contDiff_iff_contDiffAt.mpr fun z => by
        by_cases hb : ‖z - a‖ < 1 / (2 * K)
        · have hev : (fun w' => coreCut K a w' ^ 2 * f w') =ᶠ[𝓝 z] fun _ => 0 :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hb))
              fun w' hw' => by
                have hw'' : ‖w' - a‖ ≤ 1 / (2 * K) := (by simpa [Metric.mem_ball, dist_eq_norm] using hw' : ‖w' - a‖ < _).le
                simp [coreCut_zero_of_le hK_pos a w' hw'']
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hne : z ≠ a := fun h => by rw [h, sub_self, norm_zero] at hb; exact hb (by positivity)
          exact ((contDiff_coreCut hK_pos a).pow 2).contDiffAt.mul (hf z hne)
    have hv₁_cd : ContDiff ℝ smTop v₁ := by
      have heq : v₁ = fun z => (g₂ z ^ 2) * (g₁ z ^ 2 * etaX x z) - (g₁ z ^ 2) * (g₂ z ^ 2 * etaX y z) :=
        funext fun z => by dsimp [v₁]; ring
      rw [heq]
      exact (((contDiff_coreCut hK_pos y).pow 2).mul (hpair_cd x (etaX x) fun _ => contDiffAt_etaX_of_ne)).sub
        (((contDiff_coreCut hK_pos x).pow 2).mul (hpair_cd y (etaX y) fun _ => contDiffAt_etaX_of_ne))
    have hv₂_cd : ContDiff ℝ smTop v₂ := by
      have heq : v₂ = fun z => (g₂ z ^ 2) * (g₁ z ^ 2 * etaY x z) - (g₁ z ^ 2) * (g₂ z ^ 2 * etaY y z) :=
        funext fun z => by dsimp [v₂]; ring
      rw [heq]
      exact (((contDiff_coreCut hK_pos y).pow 2).mul (hpair_cd x (etaY x) fun _ => contDiffAt_etaY_of_ne)).sub
        (((contDiff_coreCut hK_pos x).pow 2).mul (hpair_cd y (etaY y) fun _ => contDiffAt_etaY_of_ne))
    let term_g : ℂ → ℝ := fun z => (dx g₁ z ^ 2 + dy g₁ z ^ 2) + (dx g₂ z ^ 2 + dy g₂ z ^ 2)
    let term_e : ℂ → ℝ := fun z => g₁ z ^ 2 * g₂ z ^ 2 * ((etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2)
    let term_r : ℂ → ℝ := fun z =>
      (Metric.closedBall x (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z +
      (Metric.closedBall y (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z
    let term_p : ℂ → ℝ := fun z =>
      (Metric.closedBall x (1 / K)).indicator (fun _ => K ^ 2 / 2) z +
      (Metric.closedBall y (1 / K)).indicator (fun _ => K ^ 2 / 2) z
    let term_c : ℂ → ℝ := fun z =>
      (starRingEnd ℂ (U.1 z) * covX U z).im * v₁ z + (starRingEnd ℂ (U.1 z) * covY U z).im * v₂ z
    have hpt : ∀ z ∈ Ω, hDens K h W z - hDens K h U z ≤
        (term_g z + term_e z + term_r z + term_p z) / 2 + s * term_c z := by
      intro z hz
      rw [hDens_eq K h W z, hDens_eq K h U z]
      have hnw : ‖W.1 z‖ = ‖U.1 z‖ * (g₁ z * g₂ z) := by
        dsimp [W, w, wBase, g₁, g₂]; rw [norm_mul]
        rcases hs with rfl | rfl
        · rw [ite_eq_left rfl, norm_mul, norm_wPt, Complex.norm_conj, norm_wPt]
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          rw [ite_eq_right hne, Complex.norm_conj, norm_mul, norm_wPt, Complex.norm_conj, norm_wPt]
      have hpot_bd : K ^ 2 / 4 * ((1 - ‖W.1 z‖ ^ 2) ^ 2 - (1 - ‖U.1 z‖ ^ 2) ^ 2) ≤ term_p z / 2 := by
        have hP := hP1 z (subset_closure hz)
        have h1m : ‖U.1 z‖ * (g₁ z * g₂ z) ≤ 1 →
            K ^ 2 / 4 * ((1 - ‖W.1 z‖ ^ 2) ^ 2 - (1 - ‖U.1 z‖ ^ 2) ^ 2) ≤ K ^ 2 / 4 := fun hle => by
          rw [hnw]
          have hnn := mul_nonneg (norm_nonneg (U.1 z)) (mul_nonneg (coreCut_mem_Icc K x z).1 (coreCut_mem_Icc K y z).1)
          have h1 : 0 ≤ 1 - (‖U.1 z‖ * (g₁ z * g₂ z)) ^ 2 := by nlinarith only [hle, hnn]
          have h2 : 1 - (‖U.1 z‖ * (g₁ z * g₂ z)) ^ 2 ≤ 1 := by linarith only [sq_nonneg (‖U.1 z‖ * (g₁ z * g₂ z))]
          have hsq1 : (1 - (‖U.1 z‖ * (g₁ z * g₂ z)) ^ 2) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
          nlinarith only [hsq1, sq_nonneg K, sq_nonneg (1 - ‖U.1 z‖ ^ 2)]
        have hle1 : ‖U.1 z‖ * (g₁ z * g₂ z) ≤ 1 := by
          have hg1 := coreCut_mem_Icc K x z; have hg2 := coreCut_mem_Icc K y z
          calc ‖U.1 z‖ * (g₁ z * g₂ z) ≤ ‖U.1 z‖ * (1 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul hg1.2 hg2.2 hg2.1 zero_le_one) (norm_nonneg _)
            _ ≤ 1 := by linarith only [hP]
        by_cases hb1 : z ∈ Metric.closedBall x (1 / K)
        · have hb2 : z ∉ Metric.closedBall y (1 / K) := hsep z hb1
          dsimp [term_p]; rw [Set.indicator_of_mem hb1, Set.indicator_of_notMem hb2, add_zero]
          have := h1m hle1; linarith only [this, sq_nonneg K]
        · by_cases hb2 : z ∈ Metric.closedBall y (1 / K)
          · dsimp [term_p]; rw [Set.indicator_of_notMem hb1, Set.indicator_of_mem hb2, zero_add]
            have := h1m hle1; linarith only [this, sq_nonneg K]
          · dsimp [term_p]; rw [Set.indicator_of_notMem hb1, Set.indicator_of_notMem hb2, add_zero]
            have hg1e : g₁ z = 1 := coreCut_one_of_ge hK_pos x z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb1)).le
            have hg2e : g₂ z = 1 := coreCut_one_of_ge hK_pos y z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb2)).le
            rw [hnw, hg1e, hg2e]; ring_nf; exact le_rfl
      have hcx_cy := cov_mul_expand U hm.1 hw_cd z
      have hP := hP1 z (subset_closure hz)
      have hg1m := coreCut_mem_Icc K x z
      have hg2m := coreCut_mem_Icc K y z
      have hcov_bd : (‖covX W z‖ ^ 2 - ‖covX U z‖ ^ 2) + (‖covY W z‖ ^ 2 - ‖covY U z‖ ^ 2) ≤
          term_g z + term_e z + term_r z + 2 * s * term_c z := by
        by_cases hzx : z = x
        · subst hzx
          have hgz : g₁ z = 0 := coreCut_zero_of_le hK_pos z z (by simp; positivity)
          have hwx0 : deriv (fun t : ℝ => w (z + (t : ℂ))) 0 = 0 := by
            have hev : (fun t : ℝ => w (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (2 * K))) fun t ht => by
                have hnt : ‖(z + (t : ℂ)) - z‖ ≤ 1 / (2 * K) := by
                  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]; exact (by simpa using ht : |t| < _).le
                dsimp [w, wBase]; split_ifs <;> simp [wPt, coreCut_zero_of_le hK_pos z _ hnt]
            rw [hev.deriv_eq, deriv_const]
          have hwy0 : deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0 = 0 := by
            have hev : (fun t : ℝ => w (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (2 * K))) fun t ht => by
                have hnt : ‖(z + Complex.I * (t : ℂ)) - z‖ ≤ 1 / (2 * K) := by
                  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact (by simpa using ht : |t| < _).le
                dsimp [w, wBase]; split_ifs <;> simp [wPt, coreCut_zero_of_le hK_pos z _ hnt]
            rw [hev.deriv_eq, deriv_const]
          have hcx0 : covX W z = 0 := by change covX (fun q => U.1 q * w q, U.2.1, U.2.2) z = 0; rw [hcx_cy.1, hwx0]; dsimp [w, wBase]; split_ifs <;> simp [wPt]
          have hcy0 : covY W z = 0 := by change covY (fun q => U.1 q * w q, U.2.1, U.2.2) z = 0; rw [hcx_cy.2, hwy0]; dsimp [w, wBase]; split_ifs <;> simp [wPt]
          rw [hcx0, hcy0, norm_zero]
          have hc0 : term_c z = 0 := by simp [term_c, v₁, v₂, hgz]
          have hnn1 : 0 ≤ term_g z := by dsimp [term_g]; positivity
          have hnn2 : 0 ≤ term_e z := by dsimp [term_e]; positivity
          have hnn3 : 0 ≤ term_r z := add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (Set.indicator_nonneg (fun _ _ => by positivity) _)
          rw [hc0]; linarith only [hnn1, hnn2, hnn3, sq_nonneg ‖covX U z‖, sq_nonneg ‖covY U z‖]
        · by_cases hzy : z = y
          · subst hzy
            have hgz : g₂ z = 0 := coreCut_zero_of_le hK_pos z z (by simp; positivity)
            have hwx0 : deriv (fun t : ℝ => w (z + (t : ℂ))) 0 = 0 := by
              have hev : (fun t : ℝ => w (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
                Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (2 * K))) fun t ht => by
                  have hnt : ‖(z + (t : ℂ)) - z‖ ≤ 1 / (2 * K) := by
                    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]; exact (by simpa using ht : |t| < _).le
                  dsimp [w, wBase]; split_ifs <;> simp [wPt, coreCut_zero_of_le hK_pos z _ hnt]
              rw [hev.deriv_eq, deriv_const]
            have hwy0 : deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0 = 0 := by
              have hev : (fun t : ℝ => w (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
                Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / (2 * K))) fun t ht => by
                  have hnt : ‖(z + Complex.I * (t : ℂ)) - z‖ ≤ 1 / (2 * K) := by
                    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                    exact (by simpa using ht : |t| < _).le
                  dsimp [w, wBase]; split_ifs <;> simp [wPt, coreCut_zero_of_le hK_pos z _ hnt]
              rw [hev.deriv_eq, deriv_const]
            have hcx0 : covX W z = 0 := by change covX (fun q => U.1 q * w q, U.2.1, U.2.2) z = 0; rw [hcx_cy.1, hwx0]; dsimp [w, wBase]; split_ifs <;> simp [wPt]
            have hcy0 : covY W z = 0 := by change covY (fun q => U.1 q * w q, U.2.1, U.2.2) z = 0; rw [hcx_cy.2, hwy0]; dsimp [w, wBase]; split_ifs <;> simp [wPt]
            rw [hcx0, hcy0, norm_zero]
            have hc0 : term_c z = 0 := by simp [term_c, v₁, v₂, hgz]
            have hnn1 : 0 ≤ term_g z := by dsimp [term_g]; positivity
            have hnn2 : 0 ≤ term_e z := by dsimp [term_e]; positivity
            have hnn3 : 0 ≤ term_r z := add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (Set.indicator_nonneg (fun _ _ => by positivity) _)
            rw [hc0]; linarith only [hnn1, hnn2, hnn3, sq_nonneg ‖covX U z‖, sq_nonneg ‖covY U z‖]
          · let u₁ : ℂ := (z - x) / (‖z - x‖ : ℂ)
            let u₂ : ℂ := (z - y) / (‖z - y‖ : ℂ)
            have hu1_n : ‖u₁‖ = 1 := by
              dsimp [u₁]; rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx))]
            have hu2_n : ‖u₂‖ = 1 := by
              dsimp [u₂]; rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzy))]
            let γ : ℂ := u₁ * starRingEnd ℂ u₂
            have hγ_n : ‖γ‖ = 1 := by dsimp [γ]; rw [norm_mul, hu1_n, Complex.norm_conj, hu2_n, mul_one]
            have hw1_eq : wPt K x z = (g₁ z : ℂ) * u₁ := by simp [wPt, g₁, u₁, hzx]
            have hw2_eq : wPt K y z = (g₂ z : ℂ) * u₂ := by simp [wPt, g₂, u₂, hzy]
            have hwb_eq : wBase z = ((g₁ z * g₂ z : ℝ) : ℂ) * γ := by
              dsimp [wBase, γ]; rw [hw1_eq, hw2_eq, map_mul, Complex.conj_ofReal]; push_cast; ring
            have hdb_x := pair_wBase_deriv_x hK_pos hzx hzy
            have hdb_y := pair_wBase_deriv_y hK_pos hzx hzy
            have hdw_x : deriv (fun t : ℝ => w (z + (t : ℂ))) 0 =
                if s = 1 then ((g₂ z * dx g₁ z + g₁ z * dx g₂ z : ℝ) : ℂ) * γ +
                  Complex.I * ((g₁ z * g₂ z * (etaX x z - etaX y z) : ℝ) : ℂ) * γ
                else ((g₂ z * dx g₁ z + g₁ z * dx g₂ z : ℝ) : ℂ) * starRingEnd ℂ γ -
                  Complex.I * ((g₁ z * g₂ z * (etaX x z - etaX y z) : ℝ) : ℂ) * starRingEnd ℂ γ := by
              rcases hs with rfl | rfl
              · simp only [w, ↓reduceIte]; rw [show wBase = fun q => wPt K x q * starRingEnd ℂ (wPt K y q) from rfl, hdb_x]; ring
              · have hne : (-1 : ℝ) ≠ 1 := by norm_num
                simp only [w, ite_eq_right hne]
                have hd0 : DifferentiableAt ℝ (fun t : ℝ => wBase (z + (t : ℂ))) 0 :=
                  (hwBase_cd.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0
                have hc : deriv (fun t : ℝ => starRingEnd ℂ (wBase (z + (t : ℂ)))) 0 =
                    starRingEnd ℂ (deriv (fun t : ℝ => wBase (z + (t : ℂ))) 0) :=
                  (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd0.hasDerivAt).deriv
                have hdbx' : deriv (fun t : ℝ => wBase (z + (t : ℂ))) 0 =
                    (((g₂ z * dx g₁ z + g₁ z * dx g₂ z : ℝ) : ℂ) +
                     Complex.I * ((g₁ z * g₂ z * (etaX x z - etaX y z) : ℝ) : ℂ)) * γ := hdb_x
                rw [hc, hdbx']
                simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
            have hdw_y : deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0 =
                if s = 1 then ((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) * γ +
                  Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ) * γ
                else ((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) * starRingEnd ℂ γ -
                  Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ) * starRingEnd ℂ γ := by
              rcases hs with rfl | rfl
              · simp only [w, ↓reduceIte]
                have hdby' : deriv (fun t : ℝ => wBase (z + Complex.I * (t : ℂ))) 0 =
                    (((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) +
                     Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ)) * γ := hdb_y
                rw [hdby']; ring
              · have hne : (-1 : ℝ) ≠ 1 := by norm_num
                simp only [w, ite_eq_right hne]
                have hd0 : DifferentiableAt ℝ (fun t : ℝ => wBase (z + Complex.I * (t : ℂ))) 0 :=
                  (hwBase_cd.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0
                have hc : deriv (fun t : ℝ => starRingEnd ℂ (wBase (z + Complex.I * (t : ℂ)))) 0 =
                    starRingEnd ℂ (deriv (fun t : ℝ => wBase (z + Complex.I * (t : ℂ))) 0) :=
                  (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd0.hasDerivAt).deriv
                have hdby' : deriv (fun t : ℝ => wBase (z + Complex.I * (t : ℂ))) 0 =
                    (((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) +
                     Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ)) * γ := hdb_y
                rw [hc, hdby']
                simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
            have hws_z : w z = if s = 1 then ((g₁ z * g₂ z : ℝ) : ℂ) * γ else ((g₁ z * g₂ z : ℝ) : ℂ) * starRingEnd ℂ γ := by
              dsimp [w]; split_ifs
              · exact hwb_eq
              · rw [hwb_eq, map_mul, Complex.conj_ofReal]
            have hdw_x' : deriv (fun t : ℝ => w (z + (t : ℂ))) 0 =
                if s = 1 then (((g₂ z * dx g₁ z + g₁ z * dx g₂ z : ℝ) : ℂ) +
                  Complex.I * ((g₁ z * g₂ z * (etaX x z - etaX y z) : ℝ) : ℂ)) * γ
                else (((g₂ z * dx g₁ z + g₁ z * dx g₂ z : ℝ) : ℂ) -
                  Complex.I * ((g₁ z * g₂ z * (etaX x z - etaX y z) : ℝ) : ℂ)) * starRingEnd ℂ γ := by
              rw [hdw_x]; split_ifs <;> ring
            have hdw_y' : deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0 =
                if s = 1 then (((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) +
                  Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ)) * γ
                else (((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) -
                  Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ)) * starRingEnd ℂ γ := by
              rw [hdw_y]; split_ifs <;> ring
            have hg12_le : g₁ z * g₂ z ≤ 1 := by nlinarith only [hg1m.1, hg1m.2, hg2m.1, hg2m.2]
            have hsx := pair_step_dir hs (mul_nonneg hg1m.1 hg2m.1) hg12_le hP hγ_n
              (c := covX U z) hws_z hdw_x'
            have hsy := pair_step_dir hs (mul_nonneg hg1m.1 hg2m.1) hg12_le hP hγ_n
              (c := covY U z) hws_z hdw_y'
            have hg_sq_le : (g₂ z * dx g₁ z + g₁ z * dx g₂ z) ^ 2 + (g₂ z * dy g₁ z + g₁ z * dy g₂ z) ^ 2 ≤ term_g z := by
              by_cases hb1 : z ∈ Metric.closedBall x (1 / K)
              · have hlt2 : 1 / K < ‖z - y‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hsep z hb1)
                obtain ⟨d2x, d2y⟩ := coreCut_d_zero_of_gt hK_pos y z hlt2
                dsimp [term_g]; rw [d2x, d2y]
                have : g₂ z ^ 2 ≤ 1 := by nlinarith only [hg2m.1, hg2m.2]
                nlinarith only [this, sq_nonneg (dx g₁ z), sq_nonneg (dy g₁ z)]
              · have hlt1 : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb1)
                obtain ⟨d1x, d1y⟩ := coreCut_d_zero_of_gt hK_pos x z hlt1
                dsimp [term_g]; rw [d1x, d1y]
                have : g₁ z ^ 2 ≤ 1 := by nlinarith only [hg1m.1, hg1m.2]
                nlinarith only [this, sq_nonneg (dx g₂ z), sq_nonneg (dy g₂ z)]
            have he_le : (g₁ z * g₂ z * (etaX x z - etaX y z)) ^ 2 + (g₁ z * g₂ z * (etaY x z - etaY y z)) ^ 2 ≤ term_e z := by
              dsimp [term_e]; exact le_of_eq (by ring)
            have hgr := hgrad z (subset_closure hz)
            have hcx_le : ‖covX U z‖ ≤ C_g * K := by
              have h1 : ‖covX U z‖ ^ 2 ≤ (C_g * K) ^ 2 := by linarith only [hgr, sq_nonneg ‖covY U z‖]
              nlinarith only [h1, norm_nonneg (covX U z), mul_pos hCg hK_pos]
            have hcy_le : ‖covY U z‖ ≤ C_g * K := by
              have h1 : ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2 := by linarith only [hgr, sq_nonneg ‖covX U z‖]
              nlinarith only [h1, norm_nonneg (covY U z), mul_pos hCg hK_pos]
            have hr_le : 2 * (g₁ z * g₂ z) * |g₂ z * dx g₁ z + g₁ z * dx g₂ z| * ‖covX U z‖ +
                2 * (g₁ z * g₂ z) * |g₂ z * dy g₁ z + g₁ z * dy g₂ z| * ‖covY U z‖ ≤ term_r z := by
              have hg12 : g₁ z * g₂ z ≤ 1 := by nlinarith only [hg1m.1, hg1m.2, hg2m.1, hg2m.2]
              by_cases hb1 : z ∈ Metric.closedBall x (1 / K)
              · have hb2 := hsep z hb1
                have hlt2 : 1 / K < ‖z - y‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb2)
                obtain ⟨d2x, d2y⟩ := coreCut_d_zero_of_gt hK_pos y z hlt2
                obtain ⟨bdx, bdy⟩ := coreCut_grad_bound hK_pos hCr x z
                dsimp [term_r]; rw [Set.indicator_of_mem hb1, Set.indicator_of_notMem hb2, add_zero, d2x, d2y]
                simp only [mul_zero, add_zero, abs_mul]
                rw [abs_of_nonneg hg2m.1]
                have hax : g₁ z * g₂ z * (g₂ z * |dx g₁ z|) * ‖covX U z‖ ≤ (4 * C_r * K) * (C_g * K) :=
                  mul_le_mul ((mul_le_of_le_one_left (mul_nonneg hg2m.1 (abs_nonneg _)) hg12).trans
                    ((mul_le_of_le_one_left (abs_nonneg _) hg2m.2).trans bdx)) hcx_le (norm_nonneg _) (by positivity)
                have hay : g₁ z * g₂ z * (g₂ z * |dy g₁ z|) * ‖covY U z‖ ≤ (4 * C_r * K) * (C_g * K) :=
                  mul_le_mul ((mul_le_of_le_one_left (mul_nonneg hg2m.1 (abs_nonneg _)) hg12).trans
                    ((mul_le_of_le_one_left (abs_nonneg _) hg2m.2).trans bdy)) hcy_le (norm_nonneg _) (by positivity)
                linarith only [hax, hay]
              · by_cases hb2 : z ∈ Metric.closedBall y (1 / K)
                · have hlt1 : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb1)
                  obtain ⟨d1x, d1y⟩ := coreCut_d_zero_of_gt hK_pos x z hlt1
                  obtain ⟨bdx, bdy⟩ := coreCut_grad_bound hK_pos hCr y z
                  dsimp [term_r]; rw [Set.indicator_of_notMem hb1, Set.indicator_of_mem hb2, zero_add, d1x, d1y]
                  simp only [mul_zero, zero_add, abs_mul]
                  rw [abs_of_nonneg hg1m.1]
                  have hax : g₁ z * g₂ z * (g₁ z * |dx g₂ z|) * ‖covX U z‖ ≤ (4 * C_r * K) * (C_g * K) :=
                    mul_le_mul ((mul_le_of_le_one_left (mul_nonneg hg1m.1 (abs_nonneg _)) hg12).trans
                      ((mul_le_of_le_one_left (abs_nonneg _) hg1m.2).trans bdx)) hcx_le (norm_nonneg _) (by positivity)
                  have hay : g₁ z * g₂ z * (g₁ z * |dy g₂ z|) * ‖covY U z‖ ≤ (4 * C_r * K) * (C_g * K) :=
                    mul_le_mul ((mul_le_of_le_one_left (mul_nonneg hg1m.1 (abs_nonneg _)) hg12).trans
                      ((mul_le_of_le_one_left (abs_nonneg _) hg1m.2).trans bdy)) hcy_le (norm_nonneg _) (by positivity)
                  linarith only [hax, hay]
                · have hlt1 : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb1)
                  have hlt2 : 1 / K < ‖z - y‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb2)
                  obtain ⟨d1x, d1y⟩ := coreCut_d_zero_of_gt hK_pos x z hlt1
                  obtain ⟨d2x, d2y⟩ := coreCut_d_zero_of_gt hK_pos y z hlt2
                  dsimp [term_r]; rw [Set.indicator_of_notMem hb1, Set.indicator_of_notMem hb2, d1x, d1y, d2x, d2y]; simp
            have hc_id : (starRingEnd ℂ (U.1 z) * covX U z).im * (g₁ z * g₂ z * (g₁ z * g₂ z * (etaX x z - etaX y z))) +
                (starRingEnd ℂ (U.1 z) * covY U z).im * (g₁ z * g₂ z * (g₁ z * g₂ z * (etaY x z - etaY y z))) = term_c z := by
              dsimp [term_c, v₁, v₂]; ring
            change ‖covX (fun q => U.1 q * w q, U.2.1, U.2.2) z‖ ^ 2 - ‖covX U z‖ ^ 2 +
              (‖covY (fun q => U.1 q * w q, U.2.1, U.2.2) z‖ ^ 2 - ‖covY U z‖ ^ 2) ≤ _
            rw [hcx_cy.1, hcx_cy.2, mul_comm (covX U z) (w z), mul_comm (covY U z) (w z)]
            have hc_s : 2 * s * ((starRingEnd ℂ (U.1 z) * covX U z).im * (g₁ z * g₂ z * (g₁ z * g₂ z * (etaX x z - etaX y z)))) +
                2 * s * ((starRingEnd ℂ (U.1 z) * covY U z).im * (g₁ z * g₂ z * (g₁ z * g₂ z * (etaY x z - etaY y z)))) = 2 * s * term_c z := by
              rw [← mul_add, hc_id]
            linarith only [hsx, hsy, hg_sq_le, he_le, hr_le, hc_s]
      have hB_eq : B W z = B U z := rfl
      have htp_nn : 0 ≤ term_p z := add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
          (Set.indicator_nonneg (fun _ _ => by positivity) _)
      rw [hB_eq]
      linarith only [hpot_bd, hcov_bd, htp_nn]
    -- Integrability & integral bounds for all 5 terms!
    have hI_g1 : Integrable (fun z => dx g₁ z ^ 2 + dy g₁ z ^ 2) :=
      (((contDiff_dx (contDiff_coreCut hK_pos x)).continuous.pow 2).add
       ((contDiff_dy (contDiff_coreCut hK_pos x)).continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1 / K)) fun z hz => by
          by_contra hb; obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos x z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb))
          exact hz (by simp [d1, d2]))
    have hI_g2 : Integrable (fun z => dx g₂ z ^ 2 + dy g₂ z ^ 2) :=
      (((contDiff_dx (contDiff_coreCut hK_pos y)).continuous.pow 2).add
       ((contDiff_dy (contDiff_coreCut hK_pos y)).continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (1 / K)) fun z hz => by
          by_contra hb; obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos y z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb))
          exact hz (by simp [d1, d2]))
    have hI_g : IntegrableOn term_g Ω := (hI_g1.add hI_g2).integrableOn
    have hbd_g : ∫ z in Ω, term_g z ≤ 64 * Real.pi * C_r ^ 2 := by
      calc ∫ z in Ω, term_g z ≤ ∫ z : ℂ, term_g z :=
            setIntegral_le_integral (hI_g1.add hI_g2) (Filter.Eventually.of_forall fun _ => by dsimp [term_g]; positivity)
        _ = (∫ z : ℂ, (dx g₁ z ^ 2 + dy g₁ z ^ 2)) + ∫ z : ℂ, (dx g₂ z ^ 2 + dy g₂ z ^ 2) := integral_add hI_g1 hI_g2
        _ ≤ 32 * Real.pi * C_r ^ 2 + 32 * Real.pi * C_r ^ 2 := add_le_add (coreCut_grad_sq_integral hK_pos hCr x) (coreCut_grad_sq_integral hK_pos hCr y)
        _ = 64 * Real.pi * C_r ^ 2 := by ring
    have hI_e : IntegrableOn term_e Ω := by
      have hce : Continuous term_e := by
        refine continuous_iff_continuousAt.mpr fun z => ?_
        by_cases hzx : z = x
        · subst hzx
          have hev : term_e =ᶠ[𝓝 z] fun _ => 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * K))) fun w hw => by
              simp [term_e, g₁, coreCut_zero_of_le hK_pos z w (by simpa [Metric.mem_ball, dist_eq_norm] using hw : ‖w - z‖ < _).le]
          exact continuousAt_const.congr hev.symm
        · by_cases hzy : z = y
          · subst hzy
            have hev : term_e =ᶠ[𝓝 z] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * K))) fun w hw => by
                simp [term_e, g₂, coreCut_zero_of_le hK_pos z w (by simpa [Metric.mem_ball, dist_eq_norm] using hw : ‖w - z‖ < _).le]
            exact continuousAt_const.congr hev.symm
          · exact (((contDiff_coreCut hK_pos x).continuous.pow 2).mul ((contDiff_coreCut hK_pos y).continuous.pow 2)).continuousAt.mul
              ((((contDiffAt_etaX_of_ne hzx).continuousAt.sub (contDiffAt_etaX_of_ne hzy).continuousAt).pow 2).add
               (((contDiffAt_etaY_of_ne hzx).continuousAt.sub (contDiffAt_etaY_of_ne hzy).continuousAt).pow 2))
      exact intOn_of_contOn_compact hΩ.2.2.1 hce.continuousOn
    have hbd_e : ∫ z in Ω, term_e z ≤ 4 * Real.pi * Real.log (K * ‖x - y‖) + 84 * Real.pi := by
      let S : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ 1 / (2 * K) ≤ ‖z - y‖}
      have hS_m : MeasurableSet S :=
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
         (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).measurableSet
      have hbd_S := integral_eta_diff_sq_le hK_pos hd
      -- Split `Ω` into `Ω ∩ S` (where `g₁² g₂² ≤ 1`) and `Ω \ S` (where `term_e = 0`).
      let fn : ℂ → ℝ := fun z => (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2
      have hS_i : IntegrableOn fn S := by
        let Ax : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ ‖x - y‖ / 2}
        let Ay : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ ‖x - y‖ / 2}
        let E : Set ℂ := {z : ℂ | ‖x - y‖ / 2 ≤ ‖z - x‖ ∧ ‖x - y‖ / 2 ≤ ‖z - y‖}
        have hS_fn_i : IntegrableOn fn (Ax ∪ Ay ∪ E) := by
          have hfn_c : ∀ {T : Set ℂ}, (∀ z ∈ T, z ≠ x) → (∀ z ∈ T, z ≠ y) → ContinuousOn fn T := fun hnx hny z hz =>
            ((((contDiffAt_etaX_of_ne (hnx z hz)).continuousAt.sub (contDiffAt_etaX_of_ne (hny z hz)).continuousAt).pow 2).add
             (((contDiffAt_etaY_of_ne (hnx z hz)).continuousAt.sub (contDiffAt_etaY_of_ne (hny z hz)).continuousAt).pow 2)).continuousWithinAt
          have hAx_i : IntegrableOn fn Ax :=
            (hfn_c (fun z hz h => by rw [h] at hz; change 1 / (2 * K) ≤ ‖x - x‖ ∧ _ at hz; rw [sub_self, norm_zero] at hz; linarith only [hz.1, show (0 : ℝ) < 1 / (2 * K) by positivity])
              (fun z hz h => by rw [h] at hz; change _ ∧ ‖y - x‖ ≤ ‖x - y‖ / 2 at hz; rw [norm_sub_rev] at hz; linarith only [hz.2, hd, show (0 : ℝ) < 4 / K by positivity])).integrableOn_compact
              ((isCompact_closedBall x (‖x - y‖ / 2)).of_isClosed_subset
                ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
                 (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
                fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2)
          have hAy_i : IntegrableOn fn Ay :=
            (hfn_c (fun z hz h => by rw [h] at hz; change _ ∧ ‖x - y‖ ≤ ‖x - y‖ / 2 at hz; linarith only [hz.2, hd, show (0 : ℝ) < 4 / K by positivity])
              (fun z hz h => by rw [h] at hz; change 1 / (2 * K) ≤ ‖y - y‖ ∧ _ at hz; rw [sub_self, norm_zero] at hz; linarith only [hz.1, show (0 : ℝ) < 1 / (2 * K) by positivity])).integrableOn_compact
              ((isCompact_closedBall y (‖x - y‖ / 2)).of_isClosed_subset
                ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
                 (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
                fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2)
          have hE_i : IntegrableOn fn E := by
            let B : Set ℂ := Metric.closedBall x (2 * ‖x - y‖)
            have hE1_i : IntegrableOn fn (E ∩ B) :=
              (hfn_c (fun z hz h => by have h1 := hz.1.1; rw [h, sub_self, norm_zero] at h1; linarith only [h1, hd, show (0 : ℝ) < 4 / K by positivity])
                (fun z hz h => by have h1 := hz.1.2; rw [h, sub_self, norm_zero] at h1; linarith only [h1, hd, show (0 : ℝ) < 4 / K by positivity])).integrableOn_compact
                ((isCompact_closedBall x (2 * ‖x - y‖)).of_isClosed_subset
                  (((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
                    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).inter Metric.isClosed_closedBall)
                  fun _ h => h.2)
            let E2 : Set ℂ := {z : ℂ | 2 * ‖x - y‖ ≤ ‖z - x‖}
            have hE2_m : MeasurableSet E2 := (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
            have hdom_i : IntegrableOn (fun z : ℂ => 4 * ‖x - y‖ ^ 2 * (‖z - x‖ ^ 4)⁻¹) E2 :=
              (integrableOn_inv_norm_four_ext x (by linarith only [hd, show (0 : ℝ) < 4 / K by positivity])).const_mul (4 * ‖x - y‖ ^ 2)
            have hE2_i : IntegrableOn fn E2 :=
              hdom_i.mono' ((hfn_c (fun z hz h => by rw [h] at hz; change 2 * ‖x - y‖ ≤ ‖x - x‖ at hz; rw [sub_self, norm_zero] at hz; linarith only [hz, hd, show (0 : ℝ) < 4 / K by positivity])
                (fun z hz h => by rw [h] at hz; change 2 * ‖x - y‖ ≤ ‖y - x‖ at hz; rw [norm_sub_rev y x] at hz; linarith only [hz, hd, show (0 : ℝ) < 4 / K by positivity])).aestronglyMeasurable hE2_m)
                ((ae_restrict_mem hE2_m).mono fun z hz => by
                  rw [Real.norm_of_nonneg (by dsimp [fn]; positivity)]
                  have hnx : 2 * ‖x - y‖ ≤ ‖z - x‖ := hz
                  have hnx_p : 0 < ‖z - x‖ := lt_of_lt_of_le (by linarith only [hd, show (0 : ℝ) < 4 / K by positivity]) hnx
                  have hny_lo : ‖z - x‖ / 2 ≤ ‖z - y‖ := by
                    have ht : ‖z - x‖ ≤ ‖z - y‖ + ‖x - y‖ := by
                      calc ‖z - x‖ = ‖(z - y) - (x - y)‖ := by congr 1; ring
                        _ ≤ _ := norm_sub_le _ _
                    linarith only [ht, hnx]
                  have hny_p : 0 < ‖z - y‖ := lt_of_lt_of_le (half_pos hnx_p) hny_lo
                  rw [show fn z = (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2 from rfl,
                      eta_diff_sq_eq x y z (sub_ne_zero.mp (norm_pos_iff.mp hnx_p)) (sub_ne_zero.mp (norm_pos_iff.mp hny_p))]
                  have hden_le : (‖z - x‖ / 2) ^ 2 * ‖z - x‖ ^ 2 ≤ ‖z - y‖ ^ 2 * ‖z - x‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hny_lo 2) (sq_nonneg _)
                  calc ‖x - y‖ ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2)
                      ≤ ‖x - y‖ ^ 2 / ((‖z - x‖ / 2) ^ 2 * ‖z - x‖ ^ 2) :=
                        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hden_le])
                    _ = 4 * ‖x - y‖ ^ 2 * (‖z - x‖ ^ 4)⁻¹ := by field_simp [hnx_p.ne']; ring)
            exact (hE1_i.union hE2_i).mono_set fun z hz => by
              by_cases h1 : ‖z - x‖ ≤ 2 * ‖x - y‖
              · exact Or.inl ⟨hz, by simpa [B, Metric.mem_closedBall, dist_eq_norm] using h1⟩
              · exact Or.inr (le_of_not_ge h1)
          exact (hAx_i.union hAy_i).union hE_i
        exact hS_fn_i.mono_set fun z hz => by
          by_cases h1 : ‖z - x‖ ≤ ‖x - y‖ / 2
          · exact Or.inl (Or.inl ⟨hz.1, h1⟩)
          · by_cases h2 : ‖z - y‖ ≤ ‖x - y‖ / 2
            · exact Or.inl (Or.inr ⟨hz.2, h2⟩)
            · exact Or.inr ⟨le_of_not_ge h1, le_of_not_ge h2⟩
      have heq_s : ∫ z in Ω, term_e z = ∫ z in Ω ∩ S, term_e z := by
        rw [← setIntegral_indicator hS_m]
        refine setIntegral_congr_fun hΩ.1.measurableSet fun z _ => ?_
        by_cases hm' : z ∈ S
        · simp [Set.indicator_of_mem hm']
        · simp [Set.indicator_of_notMem hm']
          by_cases h1 : ‖z - x‖ < 1 / (2 * K)
          · simp [term_e, g₁, coreCut_zero_of_le hK_pos x z h1.le]
          · have h2 : ‖z - y‖ < 1 / (2 * K) := by
              by_contra hge; exact hm' ⟨not_lt.mp h1, not_lt.mp hge⟩
            simp [term_e, g₂, coreCut_zero_of_le hK_pos y z h2.le]
      rw [heq_s]
      calc ∫ z in Ω ∩ S, term_e z
          ≤ ∫ z in Ω ∩ S, fn z :=
            setIntegral_mono_on (hI_e.mono_set Set.inter_subset_left) (hS_i.mono_set Set.inter_subset_right)
              (hΩ.1.measurableSet.inter hS_m) fun z _ => by
                dsimp [term_e, fn]
                have hg1 := coreCut_mem_Icc K x z; have hg2 := coreCut_mem_Icc K y z
                have hle : g₁ z ^ 2 * g₂ z ^ 2 ≤ 1 := by
                  have hg1s : g₁ z ^ 2 ≤ 1 := by nlinarith only [hg1.1, hg1.2]
                  have hg2s : g₂ z ^ 2 ≤ 1 := by nlinarith only [hg2.1, hg2.2]
                  exact (mul_le_mul hg1s hg2s (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
                calc g₁ z ^ 2 * g₂ z ^ 2 * fn z ≤ 1 * fn z := mul_le_mul_of_nonneg_right hle (by dsimp [fn]; positivity)
                  _ = fn z := one_mul _
        _ ≤ ∫ z in S, fn z :=
            setIntegral_mono_set hS_i (Filter.Eventually.of_forall fun _ => by dsimp [fn]; positivity)
              (Filter.Eventually.of_forall Set.inter_subset_right)
        _ ≤ _ := hbd_S
    have hvol_x : (volume (Metric.closedBall x (1 / K))).toReal = Real.pi / K ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / K), ENNReal.coe_toReal]
      change (1 / K) ^ 2 * Real.pi = Real.pi / K ^ 2; field_simp [hK_pos.ne']
    have hvol_y : (volume (Metric.closedBall y (1 / K))).toReal = Real.pi / K ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / K), ENNReal.coe_toReal]
      change (1 / K) ^ 2 * Real.pi = Real.pi / K ^ 2; field_simp [hK_pos.ne']
    have hI_rx : Integrable (fun z => (Metric.closedBall x (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne)
    have hI_ry : Integrable (fun z => (Metric.closedBall y (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := y) (r := 1 / K)).ne)
    have hI_r : IntegrableOn term_r Ω := (hI_rx.add hI_ry).integrableOn
    have hbd_r : ∫ z in Ω, term_r z ≤ 32 * Real.pi * C_r * C_g := by
      calc ∫ z in Ω, term_r z ≤ ∫ z : ℂ, term_r z :=
            setIntegral_le_integral (hI_rx.add hI_ry) (Filter.Eventually.of_forall fun _ => add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (Set.indicator_nonneg (fun _ _ => by positivity) _))
        _ = (∫ z : ℂ, (Metric.closedBall x (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z) +
            (∫ z : ℂ, (Metric.closedBall y (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z) := integral_add hI_rx hI_ry
        _ = Real.pi / K ^ 2 * (16 * C_r * C_g * K ^ 2) + Real.pi / K ^ 2 * (16 * C_r * C_g * K ^ 2) := by
            rw [integral_indicator measurableSet_closedBall, integral_indicator measurableSet_closedBall,
                setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, hvol_x, hvol_y]
        _ = 32 * Real.pi * C_r * C_g := by field_simp [hK_pos.ne']; ring
    have hI_px : Integrable (fun z => (Metric.closedBall x (1 / K)).indicator (fun _ => K ^ 2 / 2) z) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne)
    have hI_py : Integrable (fun z => (Metric.closedBall y (1 / K)).indicator (fun _ => K ^ 2 / 2) z) :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := y) (r := 1 / K)).ne)
    have hI_p : IntegrableOn term_p Ω := (hI_px.add hI_py).integrableOn
    have hbd_p : ∫ z in Ω, term_p z ≤ Real.pi := by
      calc ∫ z in Ω, term_p z ≤ ∫ z : ℂ, term_p z :=
            setIntegral_le_integral (hI_px.add hI_py) (Filter.Eventually.of_forall fun _ => add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (Set.indicator_nonneg (fun _ _ => by positivity) _))
        _ = (∫ z : ℂ, (Metric.closedBall x (1 / K)).indicator (fun _ => K ^ 2 / 2) z) +
            (∫ z : ℂ, (Metric.closedBall y (1 / K)).indicator (fun _ => K ^ 2 / 2) z) := integral_add hI_px hI_py
        _ = Real.pi / K ^ 2 * (K ^ 2 / 2) + Real.pi / K ^ 2 * (K ^ 2 / 2) := by
            rw [integral_indicator measurableSet_closedBall, integral_indicator measurableSet_closedBall,
                setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, hvol_x, hvol_y]
        _ = Real.pi := by field_simp [hK_pos.ne']; ring
    have hI_c : IntegrableOn term_c Ω :=
      intOn_of_contOn_compact hΩ.2.2.1
        (((Complex.continuous_im.comp ((Complex.continuous_conj.comp hm.1.1.continuous).mul (contDiff_covX hm.1).continuous)).mul hv₁_cd.continuous).add
         ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hm.1.1.continuous).mul (contDiff_covY hm.1).continuous)).mul hv₂_cd.continuous)).continuousOn
    -- Bound 5: `s * ∫_Ω term_c ≤ 2π s (B U x - B U y) + 4π C_g + 12π C_r C_g`
    have hbd_c : s * ∫ z in Ω, term_c z ≤
        2 * Real.pi * (s * (B U x - B U y)) + 4 * Real.pi * C_g + 12 * Real.pi * C_r * C_g :=
      mq2_cross_bound hΩ hCg hCr_pos hCr hK_pos hm hd hYlip hYc hYext_x hYext_y hge_y_on_B1 hge_x_on_B2 hpair_cd s hs hv₁_cd hv₂_cd
    have hRHS_i : IntegrableOn (fun z => (term_g z + term_e z + term_r z + term_p z) / 2 + s * term_c z) Ω :=
      ((((hI_g.add hI_e).add hI_r).add hI_p).div_const 2).add (hI_c.const_mul s)
    have hge_i : IntegrableOn (fun z => term_g z + term_e z) Ω := hI_g.add hI_e
    have hger_i : IntegrableOn (fun z => term_g z + term_e z + term_r z) Ω := hge_i.add hI_r
    have hgerp_i : IntegrableOn (fun z => term_g z + term_e z + term_r z + term_p z) Ω := hger_i.add hI_p
    have hlhs : ∫ z in Ω, (hDens K h W z - hDens K h U z) ≤
        ∫ z in Ω, ((term_g z + term_e z + term_r z + term_p z) / 2 + s * term_c z) :=
      setIntegral_mono_on (hWd.sub hId) hRHS_i hΩ.1.measurableSet hpt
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
  have hlog_le : Real.log (K * ‖x - y‖) ≤ Real.log (2 + K * ‖x - y‖) :=
    Real.log_le_log (mul_pos hK_pos (lt_trans (by positivity) hd)) (by linarith only)
  rw [abs_le]; constructor <;> nlinarith only [h1, h2, hlog_le, Real.pi_pos, hCg, hCr_pos]

end GeoMovingDisc
