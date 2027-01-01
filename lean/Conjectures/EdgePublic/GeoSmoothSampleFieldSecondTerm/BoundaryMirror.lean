import Mathlib
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MQ2Theo
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MP2FermiCover

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

private lemma hasDerivAt_x_at {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 :=
  (hasDerivAt_x_comp hf).congr_deriv (dx_eq_fderiv hf).symm

private lemma hasDerivAt_y_at {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 :=
  (hasDerivAt_y_comp hf).congr_deriv (dy_eq_fderiv hf).symm

private lemma eta_curl_zero' (a z : ℂ) (hne : z ≠ a) :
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
    have hnum : HasDerivAt (fun t : ℝ => -(z.im - a.im + t)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (z.im - a.im)).neg.congr_deriv (by ring)
    have hq := (hnum.div hdy_r (by simpa using hnr0)).deriv
    dsimp [dy]; rw [heq]; exact hq.trans (by simp; ring)
  rw [h1, h2]; ring

private lemma contDiffAt_etaX_ne {a z : ℂ} (hne : z ≠ a) : ContDiffAt ℝ smTop (etaX a) z := by
  have hns : (fun w : ℂ => ‖w - a‖ ^ 2) = fun w => (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 :=
    funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hd : ContDiff ℝ smTop (fun w : ℂ => ‖w - a‖ ^ 2) := by
    rw [hns]; exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  exact ((Complex.imCLM.contDiff.sub contDiff_const).neg.contDiffAt).div hd.contDiffAt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

private lemma contDiffAt_etaY_ne {a z : ℂ} (hne : z ≠ a) : ContDiffAt ℝ smTop (etaY a) z := by
  have hns : (fun w : ℂ => ‖w - a‖ ^ 2) = fun w => (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 :=
    funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hd : ContDiff ℝ smTop (fun w : ℂ => ‖w - a‖ ^ 2) := by
    rw [hns]; exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  exact ((Complex.reCLM.contDiff.sub contDiff_const).contDiffAt).div hd.contDiffAt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

private lemma eta_abs_le_inv' (a z : ℂ) (hne : z ≠ a) :
    |etaX a z| ≤ (‖z - a‖)⁻¹ ∧ |etaY a z| ≤ (‖z - a‖)⁻¹ := by
  have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  constructor
  · dsimp [etaX]; rw [abs_div, abs_neg, abs_of_pos (pow_pos hp 2)]
    exact (div_le_div_of_nonneg_right (Complex.abs_im_le_norm (z - a)) (by positivity)).trans_eq
      (by field_simp [hp.ne'])
  · dsimp [etaY]; rw [abs_div, abs_of_pos (pow_pos hp 2)]
    exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm (z - a)) (by positivity)).trans_eq
      (by field_simp [hp.ne'])

private lemma integral_curl_rem_zero' {K : ℝ} (hK : 0 < K) {x y : ℂ} (hd : 4 / K < ‖x - y‖) :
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
    (((contDiff_coreCut hK x).pow 2).sub contDiff_const).mul (hgn_cd y (etaX y) fun _ => contDiffAt_etaX_ne)
  have hfy_cd : ContDiff ℝ smTop fy :=
    (((contDiff_coreCut hK x).pow 2).sub contDiff_const).mul (hgn_cd y (etaY y) fun _ => contDiffAt_etaY_ne)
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
          linarith only [hzy, hwz, ht, show (3 : ℝ) / K - 1 / K = 2 / K by ring,
            show (1 : ℝ) / K < 2 / K by linarith only [show (0 : ℝ) < 1 / K by positivity, show (2 : ℝ) / K - 1 / K = 1 / K by ring]]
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
          hasDerivAt_x_at ((contDiffAt_etaY_ne hne_y).differentiableAt smTop_ne_zero)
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
          hasDerivAt_y_at ((contDiffAt_etaX_ne hne_y).differentiableAt smTop_ne_zero)
        dsimp [dy]; exact (hd1.mul hd2).deriv.trans (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; rfl)
      rw [hdx_fy, hdy_fx]
      have hc0 := eta_curl_zero' y z hne_y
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

private lemma pair_wBase_deriv_x' {K : ℝ} (hK : 0 < K) {x y z : ℂ} (hzx : z ≠ x) (hzy : z ≠ y) :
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

private lemma pair_wBase_deriv_y' {K : ℝ} (hK : 0 < K) {x y z : ℂ} (hzx : z ≠ x) (hzy : z ≠ y) :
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

private lemma pair_step_dir' {g12 s α β : ℝ} {p c γ dw ws : ℂ}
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

private lemma integrableOn_inv_norm_four_ext' (x : ℂ) {R : ℝ} (hR : 0 < R) :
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

/-- One-sided exterior dipole kinetic energy bound: when the second pole `y` stays at distance
    `≥ ‖x - y‖ / 8` from the integration domain, the kinetic integral has leading coefficient
    `2 π log(K ‖x - y‖)` (half of the full-plane pair integral). -/
private lemma integral_eta_diff_sq_half_le {K : ℝ} (hK : 0 < K) {x y : ℂ} (hd : 16 / K < ‖x - y‖) :
    let S : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ ‖x - y‖ / 8 ≤ ‖z - y‖}
    IntegrableOn (fun z => (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2) S ∧
    ∫ z in S, ((etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2) ≤
      2 * Real.pi * Real.log (K * ‖x - y‖) + 1050 * Real.pi := by
  intro S
  set D := ‖x - y‖
  have hD_pos : 0 < D := lt_trans (by positivity) hd
  let fn : ℂ → ℝ := fun z => (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2
  have hfn_nn : ∀ z, 0 ≤ fn z := fun z => by dsimp [fn]; positivity
  let Ax : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ D / 2}
  let E1 : Set ℂ := {z : ℂ | D / 2 ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ 2 * D ∧ D / 8 ≤ ‖z - y‖}
  let E2 : Set ℂ := {z : ℂ | 2 * D ≤ ‖z - x‖}
  have hAx_m : MeasurableSet Ax :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
     (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
  have hE1_m : MeasurableSet E1 :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      ((isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
       (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))).measurableSet
  have hE2_m : MeasurableSet E2 :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hfn_c : ∀ {T : Set ℂ}, (∀ z ∈ T, z ≠ x) → (∀ z ∈ T, z ≠ y) → ContinuousOn fn T := fun hnx hny z hz =>
    ((((contDiffAt_etaX_ne (hnx z hz)).continuousAt.sub (contDiffAt_etaX_ne (hny z hz)).continuousAt).pow 2).add
     (((contDiffAt_etaY_ne (hnx z hz)).continuousAt.sub (contDiffAt_etaY_ne (hny z hz)).continuousAt).pow 2)).continuousWithinAt
  have hAx_i : IntegrableOn fn Ax :=
    (hfn_c
      (fun z hz h => by rw [h] at hz; change 1 / (2 * K) ≤ ‖x - x‖ ∧ _ at hz; rw [sub_self, norm_zero] at hz; linarith only [hz.1, show (0 : ℝ) < 1 / (2 * K) by positivity])
      (fun z hz h => by rw [h] at hz; change _ ∧ ‖y - x‖ ≤ D / 2 at hz; rw [norm_sub_rev] at hz; linarith only [hz.2, hD_pos])).integrableOn_compact
      ((isCompact_closedBall x (D / 2)).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
         (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2)
  have hE1_i : IntegrableOn fn E1 :=
    (hfn_c
      (fun z hz h => by rw [h] at hz; change D / 2 ≤ ‖x - x‖ ∧ _ at hz; rw [sub_self, norm_zero] at hz; linarith only [hz.1, hD_pos])
      (fun z hz h => by rw [h] at hz; change _ ∧ _ ∧ D / 8 ≤ ‖y - y‖ at hz; rw [sub_self, norm_zero] at hz; linarith only [hz.2.2, hD_pos])).integrableOn_compact
      ((isCompact_closedBall x (2 * D)).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          ((isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
           (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)))
        fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2.1)
  have hdom2_i : IntegrableOn (fun z : ℂ => 4 * D ^ 2 * (‖z - x‖ ^ 4)⁻¹) E2 :=
    (integrableOn_inv_norm_four_ext' x (by linarith only [hD_pos])).const_mul (4 * D ^ 2)
  have hE2_pt : ∀ z ∈ E2, fn z ≤ 4 * D ^ 2 * (‖z - x‖ ^ 4)⁻¹ := fun z hz => by
    have hnx : 2 * D ≤ ‖z - x‖ := hz
    have hnx_p : 0 < ‖z - x‖ := by linarith only [hnx, hD_pos]
    have hny_lo : ‖z - x‖ / 2 ≤ ‖z - y‖ := by
      have ht : ‖z - x‖ ≤ ‖z - y‖ + ‖x - y‖ := by
        calc ‖z - x‖ = ‖(z - y) - (x - y)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      linarith only [ht, hnx]
    have hny_p : 0 < ‖z - y‖ := lt_of_lt_of_le (half_pos hnx_p) hny_lo
    dsimp [fn]
    rw [eta_diff_sq_eq x y z (sub_ne_zero.mp (norm_pos_iff.mp hnx_p)) (sub_ne_zero.mp (norm_pos_iff.mp hny_p))]
    have hden_le : (‖z - x‖ / 2) ^ 2 * ‖z - x‖ ^ 2 ≤ ‖z - y‖ ^ 2 * ‖z - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hny_lo 2) (sq_nonneg _)
    calc D ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2)
        ≤ D ^ 2 / ((‖z - x‖ / 2) ^ 2 * ‖z - x‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hden_le])
      _ = 4 * D ^ 2 * (‖z - x‖ ^ 4)⁻¹ := by field_simp [hnx_p.ne']; ring
  have hE2_i : IntegrableOn fn E2 :=
    hdom2_i.mono' ((hfn_c
      (fun z hz h => by rw [h] at hz; change 2 * D ≤ ‖x - x‖ at hz; rw [sub_self, norm_zero] at hz; linarith only [hz, hD_pos])
      (fun z hz h => by rw [h] at hz; change 2 * D ≤ ‖y - x‖ at hz; rw [norm_sub_rev] at hz; linarith only [hz, hD_pos])).aestronglyMeasurable hE2_m)
      ((ae_restrict_mem hE2_m).mono fun z hz => by rw [Real.norm_of_nonneg (hfn_nn z)]; exact hE2_pt z hz)
  have hS_sub : S ⊆ Ax ∪ E1 ∪ E2 := fun z hz => by
    by_cases h1 : ‖z - x‖ ≤ D / 2
    · exact Or.inl (Or.inl ⟨hz.1, h1⟩)
    · by_cases h2 : ‖z - x‖ ≤ 2 * D
      · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2, hz.2⟩)
      · exact Or.inr (le_of_not_ge h2)
  have hU_i : IntegrableOn fn (Ax ∪ E1 ∪ E2) := (hAx_i.union hE1_i).union hE2_i
  have hS_i : IntegrableOn fn S := hU_i.mono_set hS_sub
  refine ⟨hS_i, ?_⟩
  -- Bound 1: `∫_{Ax} fn ≤ 2π log(K D) + 10π`
  have hbd_Ax : ∫ z in Ax, fn z ≤ 2 * Real.pi * Real.log (K * D) + 10 * Real.pi := by
    have hinv2_i : IntegrableOn (fun z : ℂ => (‖z - x‖ ^ 2)⁻¹) Ax :=
      (ContinuousOn.inv₀ (((continuous_id.sub continuous_const).norm.pow 2).continuousOn (s := Ax)) fun z hz =>
        pow_ne_zero 2 (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * K)) hz.1).ne').integrableOn_compact
        ((isCompact_closedBall x (D / 2)).of_isClosed_subset
          ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
           (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
          fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2)
    have hinv1_i : IntegrableOn (fun z : ℂ => (10 / D) * (‖z - x‖)⁻¹) Ax :=
      ((ContinuousOn.inv₀ ((continuous_id.sub continuous_const).norm.continuousOn (s := Ax)) fun z hz =>
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * K)) hz.1).ne').integrableOn_compact
        ((isCompact_closedBall x (D / 2)).of_isClosed_subset
          ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
           (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
          fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2)).const_mul (10 / D)
    have hinv1_ball : IntegrableOn (fun z : ℂ => (‖z - x‖)⁻¹) (Metric.closedBall x (D / 2)) := by
      have hpol := Complex.lintegral_comp_polarCoord_symm
        (f := fun w : ℂ => ‖(Metric.closedBall x (D / 2)).indicator (fun z : ℂ => (‖z - x‖)⁻¹) (x + w)‖ₑ)
      have hfin : ∫⁻ w : ℂ, ‖(Metric.closedBall x (D / 2)).indicator (fun z : ℂ => (‖z - x‖)⁻¹) (x + w)‖ₑ < ⊤ := by
        rw [← hpol]
        have hle : ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 *
            ‖(Metric.closedBall x (D / 2)).indicator (fun z : ℂ => (‖z - x‖)⁻¹) (x + Complex.polarCoord.symm p)‖ₑ ≤
            ∫⁻ p in Set.Ioc 0 (D / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi, (1 : ENNReal) := by
          have hm1 : Measurable (fun p : ℝ × ℝ => (Set.Ioc 0 (D / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ENNReal)) p) :=
            Measurable.indicator measurable_const (measurableSet_Ioc.prod measurableSet_Ioo)
          calc _ ≤ ∫⁻ p in Complex.polarCoord.target, (Set.Ioc 0 (D / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ENNReal)) p := by
                refine setLIntegral_mono hm1 fun p hp => ?_
                have hp1 : 0 < p.1 := hp.1
                have hn : ‖x + Complex.polarCoord.symm p - x‖ = p.1 := by
                  rw [add_sub_cancel_left]; simp [Complex.polarCoord_symm_apply, abs_of_pos hp1]
                by_cases hle' : p.1 ≤ D / 2
                · rw [Set.indicator_of_mem (show x + Complex.polarCoord.symm p ∈ Metric.closedBall x (D / 2) by
                        rw [Metric.mem_closedBall, dist_eq_norm, hn]; exact hle'),
                      Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul hp1.le, hn,
                      mul_inv_cancel₀ hp1.ne', ENNReal.ofReal_one,
                      Set.indicator_of_mem (show p ∈ Set.Ioc 0 (D / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi from ⟨⟨hp1, hle'⟩, hp.2⟩)]
                · rw [Set.indicator_of_notMem (show x + Complex.polarCoord.symm p ∉ Metric.closedBall x (D / 2) by
                        rw [Metric.mem_closedBall, dist_eq_norm, hn]; exact hle'),
                      eNorm_zero, mul_zero]; exact zero_le
            _ ≤ ∫⁻ p : ℝ × ℝ, (Set.Ioc 0 (D / 2) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ENNReal)) p := setLIntegral_le_lintegral _ _
            _ = _ := lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo) _
        refine lt_of_le_of_lt hle ?_
        rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact (integrable_indicator_iff measurableSet_closedBall).mp
        ⟨(Measurable.indicator (measurable_id.sub measurable_const).norm.inv measurableSet_closedBall).aestronglyMeasurable,
         by rwa [HasFiniteIntegral, ← MeasureTheory.lintegral_add_left_eq_self _ x]⟩
    have hpt_Ax : ∀ z ∈ Ax, fn z ≤ (‖z - x‖ ^ 2)⁻¹ + (10 / D) * (‖z - x‖)⁻¹ := fun z hz => by
      have hzx_p : 0 < ‖z - x‖ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * K)) hz.1
      have hzy_lo : D / 2 ≤ ‖z - y‖ := by
        have ht : D ≤ ‖z - y‖ + ‖z - x‖ := by
          calc D = ‖x - y‖ := rfl
            _ = ‖(z - y) - (z - x)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        linarith only [ht, hz.2]
      have hzy_hi : ‖z - y‖ ≤ 3 / 2 * D := by
        have ht : ‖z - y‖ ≤ D + ‖z - x‖ := by
          calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by congr 1; ring
            _ ≤ ‖z - x‖ + D := norm_add_le _ _
            _ = D + ‖z - x‖ := add_comm _ _
        linarith only [ht, hz.2]
      have hzy_p : 0 < ‖z - y‖ := lt_of_lt_of_le (half_pos hD_pos) hzy_lo
      dsimp [fn]
      rw [eta_diff_sq_eq x y z (sub_ne_zero.mp (norm_pos_iff.mp hzx_p)) (sub_ne_zero.mp (norm_pos_iff.mp hzy_p))]
      have hdiff_id : D ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) - (‖z - x‖ ^ 2)⁻¹ =
          (D ^ 2 - ‖z - y‖ ^ 2) / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) := by
        field_simp [hzx_p.ne', hzy_p.ne']
      have hnum : D ^ 2 - ‖z - y‖ ^ 2 ≤ 5 / 2 * D * ‖z - x‖ := by
        have h1 : D - ‖z - y‖ ≤ ‖z - x‖ := by
          have ht : D ≤ ‖z - y‖ + ‖z - x‖ := by
            calc D = ‖x - y‖ := rfl
              _ = ‖(z - y) - (z - x)‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          linarith only [ht]
        have h2 : D + ‖z - y‖ ≤ 5 / 2 * D := by linarith only [hzy_hi]
        have h3 : 0 ≤ D + ‖z - y‖ := by positivity
        nlinarith only [h1, h2, h3, hD_pos, hzx_p]
      have hden_lo : ‖z - x‖ ^ 2 * (D / 2) ^ 2 ≤ ‖z - x‖ ^ 2 * ‖z - y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzy_lo 2) (sq_nonneg _)
      have hfrac : (D ^ 2 - ‖z - y‖ ^ 2) / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) ≤ (10 / D) * (‖z - x‖)⁻¹ := by
        by_cases hpos : 0 ≤ D ^ 2 - ‖z - y‖ ^ 2
        · calc (D ^ 2 - ‖z - y‖ ^ 2) / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2)
              ≤ (5 / 2 * D * ‖z - x‖) / (‖z - x‖ ^ 2 * (D / 2) ^ 2) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden_lo
            _ = (10 / D) * (‖z - x‖)⁻¹ := by field_simp [hD_pos.ne', hzx_p.ne']; ring
        · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (by positivity)).trans (by positivity)
      linarith only [hdiff_id, hfrac]
    have h1 := setIntegral_mono_on hAx_i (hinv2_i.add hinv1_i) hAx_m hpt_Ax
    dsimp only [Pi.add_apply] at h1
    have hle_ann : 1 / (2 * K) ≤ D / 2 := by
      have h1 : 1 / (2 * K) ≤ 8 / K := by field_simp [hK.ne']; norm_num
      have h2 : 16 / K = 2 * (8 / K) := by ring
      linarith only [hd, h1, h2]
    rw [integral_add hinv2_i hinv1_i, integral_const_mul,
        integral_inv_norm_sq_annulus x (by positivity : 0 < 1 / (2 * K)) hle_ann] at h1
    have hratio : (D / 2) / (1 / (2 * K)) = K * D := by field_simp [hK.ne']
    rw [hratio] at h1
    have h2 : ∫ z in Ax, (‖z - x‖)⁻¹ ≤ ∫ z in Metric.closedBall x (D / 2), (‖z - x‖)⁻¹ :=
      setIntegral_mono_set hinv1_ball (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall fun z hz => by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2)
    rw [integral_inv_norm_ball x (by positivity)] at h2
    have h3 : (10 / D) * ∫ z in Ax, (‖z - x‖)⁻¹ ≤ 10 * Real.pi := by
      calc (10 / D) * ∫ z in Ax, (‖z - x‖)⁻¹
          ≤ (10 / D) * (2 * Real.pi * (D / 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 10 * Real.pi := by field_simp [hD_pos.ne']
    linarith only [h1, h3]
  -- Bound 2: `∫_{E1} fn ≤ 1024 π`
  have hbd_E1 : ∫ z in E1, fn z ≤ 1024 * Real.pi := by
    have hvol : (volume (Metric.closedBall x (2 * D))).toReal = 4 * Real.pi * D ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * D), ENNReal.coe_toReal]
      change (2 * D) ^ 2 * Real.pi = 4 * Real.pi * D ^ 2; ring
    have hle_ball : ∫ z in E1, fn z ≤ ∫ _z in Metric.closedBall x (2 * D), (256 / D ^ 2) := by
      have h1 : ∫ z in E1, fn z ≤ ∫ _z in E1, (256 / D ^ 2) :=
        setIntegral_mono_on hE1_i
          ((integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 2 * D)).ne).mono_set
            fun z hz => by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2.1)
          hE1_m fun z hz => by
            have hzx_p : 0 < ‖z - x‖ := lt_of_lt_of_le (half_pos hD_pos) hz.1
            have hzy_p : 0 < ‖z - y‖ := lt_of_lt_of_le (by positivity) hz.2.2
            dsimp [fn]
            rw [eta_diff_sq_eq x y z (sub_ne_zero.mp (norm_pos_iff.mp hzx_p)) (sub_ne_zero.mp (norm_pos_iff.mp hzy_p))]
            have hden : (D / 2) ^ 2 * (D / 8) ^ 2 ≤ ‖z - x‖ ^ 2 * ‖z - y‖ ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hz.1 2) (pow_le_pow_left₀ (by positivity) hz.2.2 2)
                (by positivity) (sq_nonneg _)
            calc D ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2)
                ≤ D ^ 2 / ((D / 2) ^ 2 * (D / 8) ^ 2) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
              _ = 256 / D ^ 2 := by field_simp [hD_pos.ne']; ring
      exact h1.trans (setIntegral_mono_set
        (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 2 * D)).ne)
        (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall fun z hz => by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2.1))
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hle_ball
    calc ∫ z in E1, fn z ≤ 4 * Real.pi * D ^ 2 * (256 / D ^ 2) := hle_ball
      _ = 1024 * Real.pi := by field_simp [hD_pos.ne']; ring
  -- Bound 3: `∫_{E2} fn ≤ π`
  have hbd_E2 : ∫ z in E2, fn z ≤ Real.pi := by
    have h1 := setIntegral_mono_on hE2_i hdom2_i hE2_m hE2_pt
    rw [integral_const_mul, integral_inv_norm_four_ext x (by linarith only [hD_pos])] at h1
    have h2 : 4 * D ^ 2 * (Real.pi / (2 * D) ^ 2) = Real.pi := by field_simp [hD_pos.ne']; ring
    linarith only [h1, h2]
  have hsum : ∫ z in Ax ∪ E1 ∪ E2, fn z ≤ (∫ z in Ax, fn z) + (∫ z in E1, fn z) + ∫ z in E2, fn z := by
    have hu1 : ∫ z in Ax ∪ E1, fn z ≤ (∫ z in Ax, fn z) + ∫ z in E1, fn z := by
      have heq : Ax ∪ E1 = Ax ∪ (E1 \ Ax) := Set.union_sdiff_self.symm
      rw [heq, setIntegral_union disjoint_sdiff_self_right (hE1_m.diff hAx_m) hAx_i (hE1_i.mono_set Set.sdiff_subset)]
      have hle : ∫ z in E1 \ Ax, fn z ≤ ∫ z in E1, fn z :=
        setIntegral_mono_set hE1_i (Filter.Eventually.of_forall hfn_nn) (Filter.Eventually.of_forall Set.sdiff_subset)
      linarith only [hle]
    have heq2 : (Ax ∪ E1) ∪ E2 = (Ax ∪ E1) ∪ (E2 \ (Ax ∪ E1)) := Set.union_sdiff_self.symm
    rw [heq2, setIntegral_union disjoint_sdiff_self_right (hE2_m.diff (hAx_m.union hE1_m)) (hAx_i.union hE1_i) (hE2_i.mono_set Set.sdiff_subset)]
    have hle : ∫ z in E2 \ (Ax ∪ E1), fn z ≤ ∫ z in E2, fn z :=
      setIntegral_mono_set hE2_i (Filter.Eventually.of_forall hfn_nn) (Filter.Eventually.of_forall Set.sdiff_subset)
    linarith only [hu1, hle]
  have hmono := setIntegral_mono_set hU_i (Filter.Eventually.of_forall hfn_nn) (Filter.Eventually.of_forall hS_sub)
  linarith only [hmono, hsum, hbd_Ax, hbd_E1, hbd_E2, Real.pi_pos]

/-- Orthonormal-frame lower bound for the Fermi mirror point: if `z = c.Psi (s, τ)` with
    `|s| ≤ c.ρ / 2` and `0 < τ ≤ min (c.δ / 2) (c.r_cov / 8)` lies in `ball c.p₀ (c.r_cov / 2)`,
    then `z' := c.Psi (s, -τ)` satisfies `‖z - z'‖ = 2 * τ` and `∀ w ∈ Ω, τ / 4 ≤ ‖w - z'‖`. -/
lemma fermi_mirror_dist {Ω : Set ℂ} (c : GoodFermiChart Ω)
    {s τ : ℝ} (hs : s ∈ Set.Icc (-c.ρ / 2) (c.ρ / 2))
    (hτ_pos : 0 < τ) (_hτ_δ : τ ≤ c.δ / 2) (hτ_rc : τ ≤ c.r_cov / 8)
    (hz_b : c.Psi (s, τ) ∈ Metric.ball c.p₀ (c.r_cov / 2)) :
    ‖c.Psi (s, τ) - c.Psi (s, -τ)‖ = 2 * τ ∧
    ∀ w ∈ Ω, τ / 4 ≤ ‖w - c.Psi (s, -τ)‖ := by
  set z := c.Psi (s, τ)
  set z' := c.Psi (s, -τ)
  have hzz' : ‖z - z'‖ = 2 * τ := by
    have heq : z - z' = ((2 * τ : ℝ) : ℂ) * c.nu s := by
      dsimp [z, z', FermiChart.Psi]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hτ_pos]), c.nu_norm s, mul_one]
  refine ⟨hzz', fun w hw => ?_⟩
  by_cases hwb : w ∈ Metric.ball c.p₀ c.r_cov
  · obtain ⟨pw, hpw_mem, hpw_eq⟩ := c.hcov w ⟨hwb, subset_closure hw⟩
    set sw := pw.1
    set τw := pw.2
    have hτw_nn : 0 ≤ τw := hpw_mem.2.1
    have hslope_s : |deriv c.g s| ≤ 1 / 100 := c.hg_slope s ⟨by linarith only [hs.1, c.hρ], by linarith only [hs.2, c.hρ]⟩
    have hslope_sw : |deriv c.g sw| ≤ 1 / 100 := c.hg_slope sw ⟨by linarith only [hpw_mem.1.1, c.hρ], by linarith only [hpw_mem.1.2, c.hρ]⟩
    have hv_le2 : ∀ u, |deriv c.g u| ≤ 1 / 100 → c.v u ≤ 2 := fun u hu => by
      dsimp [FermiChart.v]
      have h1 : deriv c.g u ^ 2 ≤ (1 / 100) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have h2 : 1 + deriv c.g u ^ 2 ≤ 2 ^ 2 := by linarith only [h1]
      exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by norm_num))
    have hinv_ge : ∀ u, |deriv c.g u| ≤ 1 / 100 → 1 / 2 ≤ 1 / c.v u := fun u hu => by
      rw [one_div_le_one_div (by norm_num) (c.v_pos u)]; exact hv_le2 u hu
    have hratio_le : ∀ u, |deriv c.g u| ≤ 1 / 100 → |deriv c.g u / c.v u| ≤ 1 / 100 := fun u hu => by
      rw [abs_div, abs_of_pos (c.v_pos u)]
      exact (div_le_self (abs_nonneg _) (c.v_ge_one u)).trans hu
    have hg_lip : |c.g sw - c.g s| ≤ (1 / 100) * |sw - s| := by
      have hconv : Convex ℝ (Set.Icc (-c.ρ) c.ρ) := convex_Icc _ _
      have hdiff : ∀ u ∈ Set.Icc (-c.ρ) c.ρ, HasDerivAt c.g (deriv c.g u) u := fun u hu =>
        ((c.hg_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [hu.1, c.hρ], by linarith only [hu.2, c.hρ]⟩)).differentiableAt smTop_ne_zero).hasDerivAt
      have hnorm : ∀ u ∈ Set.Icc (-c.ρ) c.ρ, ‖deriv c.g u‖ ≤ 1 / 100 := fun u hu => by
        rw [Real.norm_eq_abs]; exact c.hg_slope u hu
      have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hdiff u hu).hasDerivWithinAt) hnorm
        (show s ∈ Set.Icc (-c.ρ) c.ρ from ⟨by linarith only [hs.1, c.hρ], by linarith only [hs.2, c.hρ]⟩)
        (show sw ∈ Set.Icc (-c.ρ) c.ρ from ⟨by linarith only [hpw_mem.1.1, c.hρ], by linarith only [hpw_mem.1.2, c.hρ]⟩)
      simpa only [Real.norm_eq_abs] using hlip
    let aw : ℝ := c.g sw + τw / c.v sw
    let bw : ℝ := sw - τw * (deriv c.g sw / c.v sw)
    let a' : ℝ := c.g s - τ / c.v s
    let b' : ℝ := s + τ * (deriv c.g s / c.v s)
    have hcomp : w - z' = (((aw - a' : ℝ) : ℂ) + Complex.I * ((bw - b' : ℝ) : ℂ)) * c.e_n := by
      have hw_eq : w - c.p₀ = ((aw : ℂ) + Complex.I * (bw : ℂ)) * c.e_n := by
        rw [← hpw_eq]; dsimp [FermiChart.Psi, FermiChart.nu, FermiChart.e_t, aw, bw, sw, τw]
        push_cast; ring
      have hz'_eq : z' - c.p₀ = ((a' : ℂ) + Complex.I * (b' : ℂ)) * c.e_n := by
        dsimp [z', FermiChart.Psi, FermiChart.nu, FermiChart.e_t, a', b']
        push_cast; ring
      calc w - z' = (w - c.p₀) - (z' - c.p₀) := by ring
        _ = ((aw : ℂ) + Complex.I * (bw : ℂ)) * c.e_n - ((a' : ℂ) + Complex.I * (b' : ℂ)) * c.e_n := by rw [hw_eq, hz'_eq]
        _ = _ := by push_cast; ring
    have ha_le : |aw - a'| ≤ ‖w - z'‖ := by
      rw [hcomp, norm_mul, c.he_n, mul_one]
      simpa using Complex.abs_re_le_norm (((aw - a' : ℝ) : ℂ) + Complex.I * ((bw - b' : ℝ) : ℂ))
    have hb_le : |bw - b'| ≤ ‖w - z'‖ := by
      rw [hcomp, norm_mul, c.he_n, mul_one]
      simpa using Complex.abs_im_le_norm (((aw - a' : ℝ) : ℂ) + Complex.I * ((bw - b' : ℝ) : ℂ))
    have ha_lo : -(1 / 100) * |sw - s| + (1 / 2) * τw + (1 / 2) * τ ≤ aw - a' := by
      have h1 : -(1 / 100) * |sw - s| ≤ c.g sw - c.g s := by linarith only [(abs_le.mp hg_lip).1]
      have h2 : (1 / 2) * τw ≤ τw / c.v sw := by
        calc (1 / 2) * τw = τw * (1 / 2) := mul_comm _ _
          _ ≤ τw * (1 / c.v sw) := mul_le_mul_of_nonneg_left (hinv_ge sw hslope_sw) hτw_nn
          _ = τw / c.v sw := by ring
      have h3 : (1 / 2) * τ ≤ τ / c.v s := by
        calc (1 / 2) * τ = τ * (1 / 2) := mul_comm _ _
          _ ≤ τ * (1 / c.v s) := mul_le_mul_of_nonneg_left (hinv_ge s hslope_s) hτ_pos.le
          _ = τ / c.v s := by ring
      dsimp [aw, a']; linarith only [h1, h2, h3]
    have hb_lo : |sw - s| - (1 / 100) * τw - (1 / 100) * τ ≤ |bw - b'| := by
      have h1 : |τw * (deriv c.g sw / c.v sw) + τ * (deriv c.g s / c.v s)| ≤ (1 / 100) * τw + (1 / 100) * τ := by
        calc _ ≤ |τw * (deriv c.g sw / c.v sw)| + |τ * (deriv c.g s / c.v s)| := abs_add_le _ _
          _ = τw * |deriv c.g sw / c.v sw| + τ * |deriv c.g s / c.v s| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hτw_nn, abs_of_nonneg hτ_pos.le]
          _ ≤ τw * (1 / 100) + τ * (1 / 100) := add_le_add
              (mul_le_mul_of_nonneg_left (hratio_le sw hslope_sw) hτw_nn)
              (mul_le_mul_of_nonneg_left (hratio_le s hslope_s) hτ_pos.le)
          _ = _ := by ring
      have h2 : |sw - s| - |τw * (deriv c.g sw / c.v sw) + τ * (deriv c.g s / c.v s)| ≤ |bw - b'| := by
        have heq : bw - b' = (sw - s) - (τw * (deriv c.g sw / c.v sw) + τ * (deriv c.g s / c.v s)) := by
          dsimp [bw, b']; ring
        rw [heq]; exact abs_sub_abs_le_abs_sub _ _
      linarith only [h1, h2]
    have hcomb : (49 / 100 : ℝ) * τ ≤ (aw - a') + (1 / 10) * |bw - b'| := by
      linarith only [ha_lo, hb_lo, abs_nonneg (sw - s), hτw_nn, hτ_pos]
    have hup : (aw - a') + (1 / 10) * |bw - b'| ≤ (11 / 10) * ‖w - z'‖ := by
      linarith only [le_abs_self (aw - a'), ha_le, hb_le]
    linarith only [hcomb, hup, hτ_pos]
  · have hwp : c.r_cov ≤ ‖w - c.p₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hwb
    have hzp : ‖z - c.p₀‖ < c.r_cov / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_b
    have hz'p : ‖z' - c.p₀‖ < 3 / 4 * c.r_cov := by
      have ht : ‖z' - c.p₀‖ ≤ ‖z - c.p₀‖ + ‖z - z'‖ := by
        calc ‖z' - c.p₀‖ = ‖(z - c.p₀) - (z - z')‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      linarith only [ht, hzp, hzz', hτ_rc]
    have htri : ‖w - c.p₀‖ ≤ ‖w - z'‖ + ‖z' - c.p₀‖ := by
      calc ‖w - c.p₀‖ = ‖(w - z') + (z' - c.p₀)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith only [hwp, hz'p, htri, hτ_rc, c.hr_cov]

open Classical in
/-- Exterior-pole vortex insertion: for `x ∈ closure Ω` and an exterior pole `y ∉ Ω` with
    `16 / K < ‖x - y‖` and `∀ w ∈ Ω, ‖x - y‖ / 8 ≤ ‖w - y‖`, we get the half-log magnetic
    field bound `|B U x - h| ≤ (1 / 2) log(K ‖x - y‖) + C`. -/
lemma exterior_pole_half_log_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {C_g C_r : ℝ} (hCg : 0 < C_g) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    {K h : ℝ} (hK : 1 ≤ K)
    {U : Field} (hm : hMin Ω K h U)
    (hgrad : ∀ z ∈ closure Ω, ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2)
    {x y : ℂ} (hx : x ∈ closure Ω) (hd : 16 / K < ‖x - y‖)
    (hy_ext : ∀ w ∈ Ω, ‖x - y‖ / 8 ≤ ‖w - y‖) :
    |B U x - h| ≤ (1 / 2) * Real.log (K * ‖x - y‖) + (16 * C_r ^ 2 + 12 * C_r * C_g + 2 * C_g + 270) := by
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
  have hYext_x : Yext x = B U x - h := by
    by_cases hmem : x ∈ Ω
    · dsimp [Yext]; exact ite_eq_left hmem
    · have hfr : x ∈ frontier Ω := ⟨hx, fun h' => hmem (interior_subset h')⟩
      dsimp [Yext]; rw [ite_eq_right hmem, hBfr x hfr]
  have hy_ball_disj : ∀ z ∈ Metric.closedBall y (1 / K), z ∉ Ω := fun z hz hΩz => by
    have h1 : ‖z - y‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have h2 : ‖x - y‖ / 8 ≤ ‖z - y‖ := hy_ext z hΩz
    linarith only [hd, h1, h2, show 16 / K / 8 = 2 * (1 / K) by ring, show (0 : ℝ) < 1 / K by positivity]
  have hYext_y_ball : ∀ z ∈ Metric.closedBall y (1 / K), Yext z = 0 := fun z hz => by
    dsimp [Yext]; exact ite_eq_right (hy_ball_disj z hz)
  have hd4 : 4 / K < ‖x - y‖ := by
    linarith only [hd, show 16 / K - 4 / K = 12 / K by ring, show (0 : ℝ) < 12 / K by positivity]
  let g₁ := coreCut K x
  let g₂ := coreCut K y
  let wBase : ℂ → ℂ := fun z => wPt K x z * starRingEnd ℂ (wPt K y z)
  have hwBase_cd : ContDiff ℝ smTop wBase :=
    (contDiff_wPt hK_pos x).mul (Complex.conjCLE.contDiff.comp (contDiff_wPt hK_pos y))
  have hge_y_on_B1 : ∀ z ∈ Metric.closedBall x (1 / K), 3 / K ≤ ‖z - y‖ := fun z hz => by
    have h1 : ‖z - x‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have ht : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; ring
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
    linarith only [hd4, h1, ht, show (4 : ℝ) / K - 1 / K = 3 / K by ring]
  have hge_x_on_B2 : ∀ z ∈ Metric.closedBall y (1 / K), 3 / K ≤ ‖z - x‖ := fun z hz => by
    have h1 : ‖z - y‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have ht : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(z - y) - (z - x)‖ := by congr 1; ring
        _ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
    linarith only [hd4, h1, ht, show (4 : ℝ) / K - 1 / K = 3 / K by ring]
  have hsign : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      -2 * Real.pi * (s * (B U x - h)) ≤
        Real.pi * Real.log (K * ‖x - y‖) +
          (32 * Real.pi * C_r ^ 2 + 24 * Real.pi * C_r * C_g + 4 * Real.pi * C_g + 530 * Real.pi) := by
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
      exact (((contDiff_coreCut hK_pos y).pow 2).mul (hpair_cd x (etaX x) fun _ => contDiffAt_etaX_ne)).sub
        (((contDiff_coreCut hK_pos x).pow 2).mul (hpair_cd y (etaX y) fun _ => contDiffAt_etaX_ne))
    have hv₂_cd : ContDiff ℝ smTop v₂ := by
      have heq : v₂ = fun z => (g₂ z ^ 2) * (g₁ z ^ 2 * etaY x z) - (g₁ z ^ 2) * (g₂ z ^ 2 * etaY y z) :=
        funext fun z => by dsimp [v₂]; ring
      rw [heq]
      exact (((contDiff_coreCut hK_pos y).pow 2).mul (hpair_cd x (etaY x) fun _ => contDiffAt_etaY_ne)).sub
        (((contDiff_coreCut hK_pos x).pow 2).mul (hpair_cd y (etaY y) fun _ => contDiffAt_etaY_ne))
    -- On `Ω`, `‖z - y‖ > 1 / K`, so `g₂ ≡ 1` and `∇g₂ ≡ 0` on `Ω`!
    have hg2_Ω : ∀ z ∈ Ω, g₂ z = 1 ∧ dx g₂ z = 0 ∧ dy g₂ z = 0 ∧ z ≠ y := fun z hz => by
      have hgt : 1 / K < ‖z - y‖ := by
        have h1 := hy_ext z hz
        linarith only [hd, h1, show 16 / K / 8 = 2 * (1 / K) by ring, show (0 : ℝ) < 1 / K by positivity]
      have ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos y z hgt
      exact ⟨coreCut_one_of_ge hK_pos y z hgt.le, d1, d2, fun h => by
        rw [h, sub_self, norm_zero] at hgt; linarith only [hgt, show (0 : ℝ) < 1 / K by positivity]⟩
    let term_g : ℂ → ℝ := fun z => dx g₁ z ^ 2 + dy g₁ z ^ 2
    let term_e : ℂ → ℝ := fun z => g₁ z ^ 2 * g₂ z ^ 2 * ((etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2)
    let term_r : ℂ → ℝ := fun z => (Metric.closedBall x (1 / K)).indicator (fun _ => 16 * C_r * C_g * K ^ 2) z
    let term_p : ℂ → ℝ := fun z => (Metric.closedBall x (1 / K)).indicator (fun _ => K ^ 2 / 2) z
    let term_c : ℂ → ℝ := fun z =>
      (starRingEnd ℂ (U.1 z) * covX U z).im * v₁ z + (starRingEnd ℂ (U.1 z) * covY U z).im * v₂ z
    have hpt : ∀ z ∈ Ω, hDens K h W z - hDens K h U z ≤
        (term_g z + term_e z + term_r z + term_p z) / 2 + s * term_c z := by
      intro z hz
      rw [hDens_eq K h W z, hDens_eq K h U z]
      obtain ⟨hg2_1, hd2x, hd2y, hzy⟩ := hg2_Ω z hz
      have hnw : ‖W.1 z‖ = ‖U.1 z‖ * g₁ z := by
        dsimp [W, w, wBase, g₁]; rw [norm_mul]
        rcases hs with rfl | rfl
        · rw [ite_eq_left rfl, norm_mul, norm_wPt, Complex.norm_conj, norm_wPt, show coreCut K y z = 1 from hg2_1, mul_one]
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          rw [ite_eq_right hne, Complex.norm_conj, norm_mul, norm_wPt, Complex.norm_conj, norm_wPt, show coreCut K y z = 1 from hg2_1, mul_one]
      have hP := hP1 z (subset_closure hz)
      have hg1m := coreCut_mem_Icc K x z
      have hpot_bd : K ^ 2 / 4 * ((1 - ‖W.1 z‖ ^ 2) ^ 2 - (1 - ‖U.1 z‖ ^ 2) ^ 2) ≤ term_p z / 2 := by
        by_cases hb1 : z ∈ Metric.closedBall x (1 / K)
        · dsimp [term_p]; rw [Set.indicator_of_mem hb1, hnw]
          have hle1 : ‖U.1 z‖ * g₁ z ≤ 1 := by nlinarith only [hP, hg1m.1, hg1m.2, norm_nonneg (U.1 z)]
          have hnn : 0 ≤ ‖U.1 z‖ * g₁ z := mul_nonneg (norm_nonneg _) hg1m.1
          have h1 : 0 ≤ 1 - (‖U.1 z‖ * g₁ z) ^ 2 := by nlinarith only [hle1, hnn]
          have h2 : 1 - (‖U.1 z‖ * g₁ z) ^ 2 ≤ 1 := by linarith only [sq_nonneg (‖U.1 z‖ * g₁ z)]
          have hsq1 : (1 - (‖U.1 z‖ * g₁ z) ^ 2) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
          nlinarith only [hsq1, sq_nonneg K, sq_nonneg (1 - ‖U.1 z‖ ^ 2)]
        · dsimp [term_p]; rw [Set.indicator_of_notMem hb1]
          have hg1e : g₁ z = 1 := coreCut_one_of_ge hK_pos x z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb1)).le
          rw [hnw, hg1e]; ring_nf; exact le_rfl
      have hcx_cy := cov_mul_expand U hm.1 hw_cd z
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
          have hnn3 : 0 ≤ term_r z := Set.indicator_nonneg (fun _ _ => by positivity) _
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
          have hdb_x := pair_wBase_deriv_x' hK_pos hzx hzy
          have hdb_y := pair_wBase_deriv_y' hK_pos hzx hzy
          have hws_z : w z = if s = 1 then ((g₁ z * g₂ z : ℝ) : ℂ) * γ else ((g₁ z * g₂ z : ℝ) : ℂ) * starRingEnd ℂ γ := by
            dsimp [w]; split_ifs
            · exact hwb_eq
            · rw [hwb_eq, map_mul, Complex.conj_ofReal]
          have hdw_x' : deriv (fun t : ℝ => w (z + (t : ℂ))) 0 =
              if s = 1 then (((g₂ z * dx g₁ z + g₁ z * dx g₂ z : ℝ) : ℂ) +
                Complex.I * ((g₁ z * g₂ z * (etaX x z - etaX y z) : ℝ) : ℂ)) * γ
              else (((g₂ z * dx g₁ z + g₁ z * dx g₂ z : ℝ) : ℂ) -
                Complex.I * ((g₁ z * g₂ z * (etaX x z - etaX y z) : ℝ) : ℂ)) * starRingEnd ℂ γ := by
            rcases hs with rfl | rfl
            · simp only [w, ↓reduceIte]; exact hdb_x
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
              rw [hc, hdbx']; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
          have hdw_y' : deriv (fun t : ℝ => w (z + Complex.I * (t : ℂ))) 0 =
              if s = 1 then (((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) +
                Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ)) * γ
              else (((g₂ z * dy g₁ z + g₁ z * dy g₂ z : ℝ) : ℂ) -
                Complex.I * ((g₁ z * g₂ z * (etaY x z - etaY y z) : ℝ) : ℂ)) * starRingEnd ℂ γ := by
            rcases hs with rfl | rfl
            · simp only [w, ↓reduceIte]; exact hdb_y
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
              rw [hc, hdby']; simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring
          have hg12_le : g₁ z * g₂ z ≤ 1 := by rw [hg2_1, mul_one]; exact hg1m.2
          have hg12_nn : 0 ≤ g₁ z * g₂ z := by rw [hg2_1, mul_one]; exact hg1m.1
          have hsx := pair_step_dir' hs hg12_nn hg12_le hP hγ_n (c := covX U z) hws_z hdw_x'
          have hsy := pair_step_dir' hs hg12_nn hg12_le hP hγ_n (c := covY U z) hws_z hdw_y'
          have hg_sq_le : (g₂ z * dx g₁ z + g₁ z * dx g₂ z) ^ 2 + (g₂ z * dy g₁ z + g₁ z * dy g₂ z) ^ 2 = term_g z := by
            dsimp [term_g]; rw [hg2_1, hd2x, hd2y]; ring
          have he_le : (g₁ z * g₂ z * (etaX x z - etaX y z)) ^ 2 + (g₁ z * g₂ z * (etaY x z - etaY y z)) ^ 2 = term_e z := by
            dsimp [term_e]; ring
          have hgr := hgrad z (subset_closure hz)
          have hcx_le : ‖covX U z‖ ≤ C_g * K := by
            have h1 : ‖covX U z‖ ^ 2 ≤ (C_g * K) ^ 2 := by linarith only [hgr, sq_nonneg ‖covY U z‖]
            nlinarith only [h1, norm_nonneg (covX U z), mul_pos hCg hK_pos]
          have hcy_le : ‖covY U z‖ ≤ C_g * K := by
            have h1 : ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2 := by linarith only [hgr, sq_nonneg ‖covX U z‖]
            nlinarith only [h1, norm_nonneg (covY U z), mul_pos hCg hK_pos]
          have hr_le : 2 * (g₁ z * g₂ z) * |g₂ z * dx g₁ z + g₁ z * dx g₂ z| * ‖covX U z‖ +
              2 * (g₁ z * g₂ z) * |g₂ z * dy g₁ z + g₁ z * dy g₂ z| * ‖covY U z‖ ≤ term_r z := by
            rw [hg2_1, hd2x, hd2y]; simp only [mul_one, one_mul, mul_zero, add_zero]
            by_cases hb1 : z ∈ Metric.closedBall x (1 / K)
            · obtain ⟨bdx, bdy⟩ := coreCut_grad_bound hK_pos hCr x z
              dsimp [term_r]; rw [Set.indicator_of_mem hb1]
              have hax : g₁ z * |dx g₁ z| * ‖covX U z‖ ≤ (4 * C_r * K) * (C_g * K) :=
                mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hg1m.2).trans bdx) hcx_le (norm_nonneg _) (by positivity)
              have hay : g₁ z * |dy g₁ z| * ‖covY U z‖ ≤ (4 * C_r * K) * (C_g * K) :=
                mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hg1m.2).trans bdy) hcy_le (norm_nonneg _) (by positivity)
              linarith only [hax, hay]
            · obtain ⟨d1x, d1y⟩ := coreCut_d_zero_of_gt hK_pos x z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb1))
              dsimp [term_r]; rw [Set.indicator_of_notMem hb1, d1x, d1y]; simp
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
      have htp_nn : 0 ≤ term_p z := Set.indicator_nonneg (fun _ _ => by positivity) _
      rw [hB_eq]; linarith only [hpot_bd, hcov_bd, htp_nn]
    -- Integral bounds for all 5 terms
    have hI_g1 : Integrable term_g :=
      (((contDiff_dx (contDiff_coreCut hK_pos x)).continuous.pow 2).add
       ((contDiff_dy (contDiff_coreCut hK_pos x)).continuous.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1 / K)) fun z hz => by
          by_contra hb; obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos x z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb))
          exact hz (by simp [d1, d2]))
    have hI_g : IntegrableOn term_g Ω := hI_g1.integrableOn
    have hbd_g : ∫ z in Ω, term_g z ≤ 32 * Real.pi * C_r ^ 2 :=
      (setIntegral_le_integral hI_g1 (Filter.Eventually.of_forall fun _ => by dsimp [term_g]; positivity)).trans
        (coreCut_grad_sq_integral hK_pos hCr x)
    have hI_e : IntegrableOn term_e Ω := by
      have hce : Continuous term_e := continuous_iff_continuousAt.mpr fun z => by
        by_cases hzx : z = x
        · subst hzx
          have hev : term_e =ᶠ[𝓝 z] fun _ => 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * K))) fun w' hw' => by
              simp [term_e, g₁, coreCut_zero_of_le hK_pos z w' (by simpa [Metric.mem_ball, dist_eq_norm] using hw' : ‖w' - z‖ < _).le]
          exact continuousAt_const.congr hev.symm
        · by_cases hzy : z = y
          · subst hzy
            have hev : term_e =ᶠ[𝓝 z] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < 1 / (2 * K))) fun w' hw' => by
                simp [term_e, g₂, coreCut_zero_of_le hK_pos z w' (by simpa [Metric.mem_ball, dist_eq_norm] using hw' : ‖w' - z‖ < _).le]
            exact continuousAt_const.congr hev.symm
          · exact (((contDiff_coreCut hK_pos x).continuous.pow 2).mul ((contDiff_coreCut hK_pos y).continuous.pow 2)).continuousAt.mul
              ((((contDiffAt_etaX_ne hzx).continuousAt.sub (contDiffAt_etaX_ne hzy).continuousAt).pow 2).add
               (((contDiffAt_etaY_ne hzx).continuousAt.sub (contDiffAt_etaY_ne hzy).continuousAt).pow 2))
      exact intOn_of_contOn_compact hΩ.2.2.1 hce.continuousOn
    have hbd_e : ∫ z in Ω, term_e z ≤ 2 * Real.pi * Real.log (K * ‖x - y‖) + 1050 * Real.pi := by
      let S : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ ‖x - y‖ / 8 ≤ ‖z - y‖}
      have hS_m : MeasurableSet S :=
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
         (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).measurableSet
      obtain ⟨hS_i, hbd_S⟩ := integral_eta_diff_sq_half_le hK_pos hd
      let fn : ℂ → ℝ := fun z => (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2
      have heq_s : ∫ z in Ω, term_e z = ∫ z in Ω ∩ S, term_e z := by
        rw [← setIntegral_indicator hS_m]
        refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
        by_cases hm' : z ∈ S
        · simp [Set.indicator_of_mem hm']
        · simp [Set.indicator_of_notMem hm']
          have h1 : ‖z - x‖ < 1 / (2 * K) := by
            by_contra hge; exact hm' ⟨not_lt.mp hge, hy_ext z hz⟩
          simp [term_e, g₁, coreCut_zero_of_le hK_pos x z h1.le]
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
    have hI_rx : Integrable term_r :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne)
    have hI_r : IntegrableOn term_r Ω := hI_rx.integrableOn
    have hbd_r : ∫ z in Ω, term_r z ≤ 16 * Real.pi * C_r * C_g := by
      calc ∫ z in Ω, term_r z ≤ ∫ z : ℂ, term_r z :=
            setIntegral_le_integral hI_rx (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
        _ = Real.pi / K ^ 2 * (16 * C_r * C_g * K ^ 2) := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real, hvol_x]
        _ = 16 * Real.pi * C_r * C_g := by field_simp [hK_pos.ne']
    have hI_px : Integrable term_p :=
      (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne)
    have hI_p : IntegrableOn term_p Ω := hI_px.integrableOn
    have hbd_p : ∫ z in Ω, term_p z ≤ Real.pi / 2 := by
      calc ∫ z in Ω, term_p z ≤ ∫ z : ℂ, term_p z :=
            setIntegral_le_integral hI_px (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
        _ = Real.pi / K ^ 2 * (K ^ 2 / 2) := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real, hvol_x]
        _ = Real.pi / 2 := by field_simp [hK_pos.ne']
    have hI_c : IntegrableOn term_c Ω :=
      intOn_of_contOn_compact hΩ.2.2.1
        (((Complex.continuous_im.comp ((Complex.continuous_conj.comp hm.1.1.continuous).mul (contDiff_covX hm.1).continuous)).mul hv₁_cd.continuous).add
         ((Complex.continuous_im.comp ((Complex.continuous_conj.comp hm.1.1.continuous).mul (contDiff_covY hm.1).continuous)).mul hv₂_cd.continuous)).continuousOn
    -- Cross term: `s * ∫_Ω term_c ≤ 2π s (B U x - h) + 2π C_g + 6π C_r C_g` (since `Yext ≡ 0` on `B(y, 1/K)`)!
    have hbd_c : s * ∫ z in Ω, term_c z ≤
        2 * Real.pi * (s * (B U x - h)) + 2 * Real.pi * C_g + 6 * Real.pi * C_r * C_g := by
      rw [ibp_vortex_cross hΩ hK_pos hm hv₁_cd hv₂_cd]
      let ρ₁ : ℂ → ℝ := fun z => 2 * g₁ z * (dx g₁ z * etaY x z - dy g₁ z * etaX x z)
      let rem₁ : ℂ → ℝ := fun z => 2 * g₁ z * (dx g₁ z * etaY y z - dy g₁ z * etaX y z)
      have hdiv_on_Ω : ∀ z ∈ Ω, dx v₂ z - dy v₁ z = ρ₁ z - rem₁ z := fun z hz => by
        have hgt2 : 1 / K < ‖z - y‖ := by
          have h1 := hy_ext z hz
          linarith only [hd, h1, show 16 / K / 8 = 2 * (1 / K) by ring, show (0 : ℝ) < 1 / K by positivity]
        have hne_y : z ≠ y := fun h => by rw [h, sub_self, norm_zero] at hgt2; linarith only [hgt2, show (0 : ℝ) < 1 / K by positivity]
        have hopen : ∀ᶠ w' in 𝓝 z, 1 / K < ‖w' - y‖ :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds z (sub_pos.mpr hgt2)) fun w' hw' => by
            have hwz : ‖w' - z‖ < ‖z - y‖ - 1 / K := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
            have ht : ‖z - y‖ ≤ ‖w' - y‖ + ‖w' - z‖ := by
              calc ‖z - y‖ = ‖(w' - y) - (w' - z)‖ := by congr 1; ring
                _ ≤ _ := norm_sub_le _ _
            linarith only [hwz, ht]
        have hev_v1 : v₁ =ᶠ[𝓝 z] fun w' => g₁ w' ^ 2 * etaX x w' - g₁ w' ^ 2 * etaX y w' :=
          hopen.mono fun w' hw' => by simp [v₁, g₂, coreCut_one_of_ge hK_pos y w' hw'.le]; ring
        have hev_v2 : v₂ =ᶠ[𝓝 z] fun w' => g₁ w' ^ 2 * etaY x w' - g₁ w' ^ 2 * etaY y w' :=
          hopen.mono fun w' hw' => by simp [v₂, g₂, coreCut_one_of_ge hK_pos y w' hw'.le]; ring
        have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
          have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
          simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
        have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
          have hc : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
            (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
        have hdx_v2 : dx v₂ z = dx (fun w' => g₁ w' ^ 2 * etaY x w') z - dx (fun w' => g₁ w' ^ 2 * etaY y w') z := by
          have h1 : dx v₂ z = dx (fun w' => g₁ w' ^ 2 * etaY x w' - g₁ w' ^ 2 * etaY y w') z := by
            dsimp only [dx]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_v2 htx)
          rw [h1]; dsimp only [dx]
          have hd1 := hasDerivAt_x_at ((hpair_cd x (etaY x) fun _ => contDiffAt_etaY_ne).differentiable smTop_ne_zero z)
          have hd2 := hasDerivAt_x_at ((((contDiff_coreCut hK_pos x).pow 2).contDiffAt.mul (contDiffAt_etaY_ne hne_y)).differentiableAt smTop_ne_zero)
          exact (hd1.sub hd2).deriv
        have hdy_v1 : dy v₁ z = dy (fun w' => g₁ w' ^ 2 * etaX x w') z - dy (fun w' => g₁ w' ^ 2 * etaX y w') z := by
          have h1 : dy v₁ z = dy (fun w' => g₁ w' ^ 2 * etaX x w' - g₁ w' ^ 2 * etaX y w') z := by
            dsimp only [dy]; exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_v1 hty)
          rw [h1]; dsimp only [dy]
          have hd1 := hasDerivAt_y_at ((hpair_cd x (etaX x) fun _ => contDiffAt_etaX_ne).differentiable smTop_ne_zero z)
          have hd2 := hasDerivAt_y_at ((((contDiff_coreCut hK_pos x).pow 2).contDiffAt.mul (contDiffAt_etaX_ne hne_y)).differentiableAt smTop_ne_zero)
          exact (hd1.sub hd2).deriv
        have hself : dx (fun w' => g₁ w' ^ 2 * etaY x w') z - dy (fun w' => g₁ w' ^ 2 * etaX x w') z = ρ₁ z := by
          have h := div_coreCut_sq_eta hK_pos x z; dsimp only at h; rw [h]
          split_ifs with hz'
          · subst hz'; simp [ρ₁, g₁, coreCut_zero_of_le hK_pos z z (by simp; positivity)]
          · rfl
        have hprod : dx (fun w' => g₁ w' ^ 2 * etaY y w') z - dy (fun w' => g₁ w' ^ 2 * etaX y w') z = rem₁ z := by
          have hd1x : HasDerivAt (fun t : ℝ => g₁ (z + (t : ℂ)) ^ 2) (2 * g₁ z * dx g₁ z) 0 :=
            ((hasDerivAt_x_at ((contDiff_coreCut hK_pos x).differentiable smTop_ne_zero z)).pow 2).congr_deriv
              (by simp only [Complex.ofReal_zero, add_zero]; ring)
          have hd2x := hasDerivAt_x_at ((contDiffAt_etaY_ne hne_y).differentiableAt smTop_ne_zero)
          have hd1y : HasDerivAt (fun t : ℝ => g₁ (z + Complex.I * (t : ℂ)) ^ 2) (2 * g₁ z * dy g₁ z) 0 :=
            ((hasDerivAt_y_at ((contDiff_coreCut hK_pos x).differentiable smTop_ne_zero z)).pow 2).congr_deriv
              (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring)
          have hd2y := hasDerivAt_y_at ((contDiffAt_etaX_ne hne_y).differentiableAt smTop_ne_zero)
          have h1' : dx (fun w' => g₁ w' ^ 2 * etaY y w') z = 2 * g₁ z * dx g₁ z * etaY y z + g₁ z ^ 2 * dx (etaY y) z := by
            dsimp only [dx]; exact (hd1x.mul hd2x).deriv.trans (by simp only [Complex.ofReal_zero, add_zero]; rfl)
          have h2' : dy (fun w' => g₁ w' ^ 2 * etaX y w') z = 2 * g₁ z * dy g₁ z * etaX y z + g₁ z ^ 2 * dy (etaX y) z := by
            dsimp only [dy]; exact (hd1y.mul hd2y).deriv.trans (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; rfl)
          rw [h1', h2']; dsimp [rem₁]; linear_combination g₁ z ^ 2 * eta_curl_zero' y z hne_y
        rw [hdx_v2, hdy_v1]; linarith only [hself, hprod]
      have hdiv_a : ∀ z, ρ₁ z = dx (fun w' => g₁ w' ^ 2 * etaY x w') z - dy (fun w' => g₁ w' ^ 2 * etaX x w') z := fun z => by
        have h := div_coreCut_sq_eta hK_pos x z; dsimp only at h; rw [h]
        split_ifs with hz'
        · subst hz'; simp [ρ₁, g₁, coreCut_zero_of_le hK_pos z z (by simp; positivity)]
        · rfl
      have hρ_supp : ∀ z, z ∉ Metric.closedBall x (1 / K) → ρ₁ z = 0 := fun z hz => by
        obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos x z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
        simp [ρ₁, g₁, d1, d2]
      have hρ_cd : ContDiff ℝ smTop ρ₁ := by
        have heq : ρ₁ = fun z => dx (fun w' => g₁ w' ^ 2 * etaY x w') z - dy (fun w' => g₁ w' ^ 2 * etaX x w') z := funext hdiv_a
        rw [heq]; exact (contDiff_dx (hpair_cd x (etaY x) fun _ => contDiffAt_etaY_ne)).sub (contDiff_dy (hpair_cd x (etaX x) fun _ => contDiffAt_etaX_ne))
      have hρ_cs : HasCompactSupport ρ₁ := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1 / K)) fun z hz => by
        by_contra hb; exact hz (hρ_supp z hb)
      have hρ_i : Integrable ρ₁ := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
      have hρ_nn : ∀ z, 0 ≤ ρ₁ z := fun z => coreCut_curl_eta_nonneg hK_pos x z
      have hρ_tot : ∫ z : ℂ, ρ₁ z = 2 * Real.pi := by simp_rw [hdiv_a]; exact integral_div_coreCut_sq_eta hK_pos x
      have hYρ_i : Integrable (fun z => Yext z * ρ₁ z) := (hYc.mul hρ_cd.continuous).integrable_of_hasCompactSupport hρ_cs.mul_left
      have hB1 : s * ∫ z : ℂ, Yext z * ρ₁ z ≤ 2 * Real.pi * (s * (B U x - h)) + 2 * Real.pi * C_g := by
        rw [← integral_const_mul]
        calc ∫ z : ℂ, s * (Yext z * ρ₁ z)
            ≤ ∫ z : ℂ, (s * (Yext x * ρ₁ z) + C_g * ρ₁ z) :=
              integral_mono (hYρ_i.const_mul s) (((hρ_i.const_mul (Yext x)).const_mul s).add (hρ_i.const_mul C_g)) fun z => by
                by_cases hb : z ∈ Metric.closedBall x (1 / K)
                · have hdiff : |Yext z - Yext x| ≤ C_g := by
                    calc |Yext z - Yext x| ≤ C_g * K * ‖z - x‖ := hYlip z x
                      _ ≤ C_g * K * (1 / K) := mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb) (by positivity)
                      _ = C_g := by field_simp [hK_pos.ne']
                  have h1 : s * (Yext z - Yext x) ≤ C_g := by
                    rcases hs with rfl | rfl <;> linarith only [(abs_le.mp hdiff).1, (abs_le.mp hdiff).2]
                  linarith only [mul_le_mul_of_nonneg_right h1 (hρ_nn z)]
                · simp [hρ_supp z hb]
          _ = (s * Yext x + C_g) * ∫ z : ℂ, ρ₁ z := by
              rw [integral_add ((hρ_i.const_mul (Yext x)).const_mul s) (hρ_i.const_mul C_g),
                  integral_const_mul, integral_const_mul, integral_const_mul]; ring
          _ = 2 * Real.pi * (s * (B U x - h)) + 2 * Real.pi * C_g := by rw [hρ_tot, hYext_x]; ring
      have hrem_supp : ∀ z, z ∉ Metric.closedBall x (1 / K) → rem₁ z = 0 := fun z hz => by
        obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos x z (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
        simp [rem₁, g₁, d1, d2]
      have hrem_cd : ContDiff ℝ smTop rem₁ := contDiff_iff_contDiffAt.mpr fun z => by
        by_cases hb : z ∈ Metric.closedBall x (1 / K)
        · have hzy : 3 / K ≤ ‖z - y‖ := hge_y_on_B1 z hb
          have hne_y : z ≠ y := fun h => by rw [h, sub_self, norm_zero] at hzy; linarith only [hzy, show (0 : ℝ) < 3 / K by positivity]
          exact (contDiff_const.mul (contDiff_coreCut hK_pos x)).contDiffAt.mul
            (((contDiff_dx (contDiff_coreCut hK_pos x)).contDiffAt.mul (contDiffAt_etaY_ne hne_y)).sub
             ((contDiff_dy (contDiff_coreCut hK_pos x)).contDiffAt.mul (contDiffAt_etaX_ne hne_y)))
        · have hlt : 1 / K < ‖z - x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hb)
          have hev : rem₁ =ᶠ[𝓝 z] fun _ => 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds z (sub_pos.mpr hlt)) fun w' hw' => by
              have hwz : ‖w' - z‖ < ‖z - x‖ - 1 / K := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
              have ht : ‖z - x‖ ≤ ‖w' - x‖ + ‖w' - z‖ := by
                calc ‖z - x‖ = ‖(w' - x) - (w' - z)‖ := by congr 1; ring
                  _ ≤ _ := norm_sub_le _ _
              obtain ⟨d1, d2⟩ := coreCut_d_zero_of_gt hK_pos x w' (by linarith only [hwz, ht])
              simp [rem₁, g₁, d1, d2]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hrem_cs : HasCompactSupport rem₁ := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (1 / K)) fun z hz => by
        by_contra hb; exact hz (hrem_supp z hb)
      have hrem_i : Integrable rem₁ := hrem_cd.continuous.integrable_of_hasCompactSupport hrem_cs
      have hYr_i : Integrable (fun z => Yext z * rem₁ z) := (hYc.mul hrem_cd.continuous).integrable_of_hasCompactSupport hrem_cs.mul_left
      have hBr1 : |∫ z : ℂ, Yext z * rem₁ z| ≤ 6 * Real.pi * C_r * C_g := by
        have hzero : ∫ z : ℂ, rem₁ z = 0 := integral_curl_rem_zero' hK_pos hd4
        have hsub_eq : ∫ z : ℂ, Yext z * rem₁ z = ∫ z : ℂ, (Yext z - Yext x) * rem₁ z := by
          have heq_f : (fun z => (Yext z - Yext x) * rem₁ z) = fun z => Yext z * rem₁ z - Yext x * rem₁ z := funext fun z => by ring
          rw [heq_f, integral_sub hYr_i (hrem_i.const_mul (Yext x)), integral_const_mul, hzero, mul_zero, sub_zero]
        have hdom_i : Integrable ((Metric.closedBall x (1 / K)).indicator fun _ => 6 * C_r * C_g * K ^ 2) :=
          (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1 / K)).ne)
        rw [hsub_eq]
        calc |∫ z : ℂ, (Yext z - Yext x) * rem₁ z|
            ≤ ∫ z : ℂ, |(Yext z - Yext x) * rem₁ z| := by rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Real.norm_eq_abs])
          _ ≤ ∫ z : ℂ, (Metric.closedBall x (1 / K)).indicator (fun _ => 6 * C_r * C_g * K ^ 2) z := by
              refine integral_mono (((hYr_i.sub (hrem_i.const_mul (Yext x))).congr (Filter.Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)).abs) hdom_i fun z => ?_
              by_cases hb : z ∈ Metric.closedBall x (1 / K)
              · rw [Set.indicator_of_mem hb, abs_mul]
                have hza : ‖z - x‖ ≤ 1 / K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
                have hdy_bd : |Yext z - Yext x| ≤ C_g := by
                  calc |Yext z - Yext x| ≤ C_g * K * ‖z - x‖ := hYlip z x
                    _ ≤ C_g * K * (1 / K) := mul_le_mul_of_nonneg_left hza (by positivity)
                    _ = C_g := by field_simp [hK_pos.ne']
                have hzb : 3 / K ≤ ‖z - y‖ := hge_y_on_B1 z hb
                have hne_y : z ≠ y := fun h => by rw [h, sub_self, norm_zero] at hzb; linarith only [hzb, show (0 : ℝ) < 3 / K by positivity]
                obtain ⟨he1, he2⟩ := eta_abs_le_inv' y z hne_y
                have hinv_le : (‖z - y‖)⁻¹ ≤ K / 3 := (inv_le_iff_one_le_mul₀ (by linarith only [hzb, show (0 : ℝ) < 3 / K by positivity])).mpr (by
                  have := mul_le_mul_of_nonneg_right hzb (by positivity : 0 ≤ K / 3)
                  field_simp [hK_pos.ne'] at this; linarith only [this])
                obtain ⟨gd1, gd2⟩ := coreCut_grad_bound hK_pos hCr x z
                have hg_m := coreCut_mem_Icc K x z
                have hrem_abs : |rem₁ z| ≤ 6 * C_r * K ^ 2 := by
                  dsimp [rem₁, g₁]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hg_m.1]
                  have hs1 : |dx (coreCut K x) z * etaY y z - dy (coreCut K x) z * etaX y z| ≤
                      4 * C_r * K * (K / 3) + 4 * C_r * K * (K / 3) := by
                    have h0 := abs_sub (dx (coreCut K x) z * etaY y z) (dy (coreCut K x) z * etaX y z)
                    rw [abs_mul, abs_mul] at h0
                    exact h0.trans (add_le_add (mul_le_mul gd1 (he2.trans hinv_le) (abs_nonneg _) (by positivity))
                      (mul_le_mul gd2 (he1.trans hinv_le) (abs_nonneg _) (by positivity)))
                  calc 2 * coreCut K x z * |dx (coreCut K x) z * etaY y z - dy (coreCut K x) z * etaX y z|
                      ≤ 2 * 1 * (4 * C_r * K * (K / 3) + 4 * C_r * K * (K / 3)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hg_m.2 (by norm_num)) hs1 (abs_nonneg _) (by norm_num)
                    _ ≤ 6 * C_r * K ^ 2 := by nlinarith only [hCr_pos, sq_nonneg K]
                exact (mul_le_mul hdy_bd hrem_abs (abs_nonneg _) hCg.le).trans_eq (by ring)
              · rw [Set.indicator_of_notMem hb, hrem_supp z hb, mul_zero, abs_zero]
          _ = 6 * Real.pi * C_r * C_g := by
              rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real, hvol_x]; field_simp [hK_pos.ne']
      have htot_eq : ∫ z in Ω, (B U z - h) * (dx v₂ z - dy v₁ z) =
          ∫ z : ℂ, Yext z * (ρ₁ z - rem₁ z) := by
        have h1 : ∫ z in Ω, (B U z - h) * (dx v₂ z - dy v₁ z) = ∫ z in Ω, Yext z * (ρ₁ z - rem₁ z) :=
          setIntegral_congr_fun hΩ.1.measurableSet fun z hz => by dsimp [Yext]; rw [ite_eq_left hz, hdiv_on_Ω z hz]
        rw [h1]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
          have : Yext z = 0 := by dsimp [Yext]; exact ite_eq_right fun h => (hz h).elim
          rw [this, zero_mul]
      rw [htot_eq]
      have hrew : ∫ z : ℂ, Yext z * (ρ₁ z - rem₁ z) = (∫ z : ℂ, Yext z * ρ₁ z) - ∫ z : ℂ, Yext z * rem₁ z := by
        have h1 : (fun z => Yext z * (ρ₁ z - rem₁ z)) = fun z => Yext z * ρ₁ z - Yext z * rem₁ z := funext fun z => by ring
        rw [h1, integral_sub hYρ_i hYr_i]
      rw [hrew]
      have hs1 : -s * ∫ z : ℂ, Yext z * rem₁ z ≤ 6 * Real.pi * C_r * C_g := by
        rcases hs with rfl | rfl <;> linarith only [(abs_le.mp hBr1).1, (abs_le.mp hBr1).2]
      linarith only [hB1, hs1]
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
    have hpi1 : 0 ≤ Real.pi * C_r ^ 2 := by positivity
    have hpi2 : 0 ≤ Real.pi * C_r * C_g := by positivity
    have hpi3 : 0 ≤ Real.pi * C_g := by positivity
    linarith only [hmin_le, hlhs, hbd_g, hbd_e, hbd_r, hbd_p, hbd_c, Real.pi_pos, hpi1, hpi2, hpi3]
  have h1 := hsign 1 (Or.inl rfl)
  have h2 := hsign (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> nlinarith only [h1, h2, Real.pi_pos, hCg, hCr_pos]

/-- Helper: if `z ∈ closure Ω` and `¬ Metric.closedBall z R ⊆ Ω` with `0 < R`, there exists
    `q ∈ frontier Ω` with `‖z - q‖ ≤ R`. -/
lemma exists_frontier_near_of_not_closedBall {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {z : ℂ} (hz : z ∈ closure Ω) {R : ℝ} (_hR : 0 < R) (hnot : ¬ Metric.closedBall z R ⊆ Ω) :
    ∃ q ∈ frontier Ω, ‖z - q‖ ≤ R := by
  obtain ⟨w, hw_b, hw_not⟩ := Set.not_subset.mp hnot
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | z + (t : ℂ) * (w - z) ∉ Ω}
  have hA_ne : A.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa using hw_not⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ ht => ht.1.1⟩
  let t₀ := sInf A
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf hA_ne fun _ ht => ht.1.1, csInf_le hA_bdd ⟨⟨by norm_num, le_rfl⟩, by simpa using hw_not⟩⟩
  have hA_cl : IsClosed A :=
    isClosed_Icc.inter (hΩ.1.isClosed_compl.preimage
      (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)))
  have ht₀_not : z + (t₀ : ℂ) * (w - z) ∉ Ω := (hA_cl.csInf_mem hA_ne hA_bdd).2
  have ht₀_cl : z + (t₀ : ℂ) * (w - z) ∈ closure Ω := by
    rcases ht₀_mem.1.eq_or_lt with h0 | hpos
    · simpa [← h0] using hz
    · rw [Metric.mem_closure_iff]; intro ε hε
      have hct : ContinuousAt (fun t : ℝ => z + (t : ℂ) * (w - z)) t₀ :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      obtain ⟨η, hη, hη_p⟩ := Metric.tendsto_nhds.mp hct.tendsto ε hε |> Metric.eventually_nhds_iff.mp
      let s := max 0 (t₀ - η / 2)
      have hs_lt : s < t₀ := max_lt hpos (by linarith only [hη])
      have hs_Ω : z + (s : ℂ) * (w - z) ∈ Ω := by
        by_contra hnot'
        exact not_lt_of_ge (csInf_le hA_bdd ⟨⟨le_max_left _ _, hs_lt.le.trans ht₀_mem.2⟩, hnot'⟩) hs_lt
      refine ⟨z + (s : ℂ) * (w - z), hs_Ω, ?_⟩
      have hd : dist s t₀ < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        linarith only [le_max_right 0 (t₀ - η / 2), hη]
      simpa [dist_comm] using hη_p hd
  refine ⟨z + (t₀ : ℂ) * (w - z), ⟨ht₀_cl, by rwa [hΩ.1.interior_eq]⟩, ?_⟩
  have hw_d : ‖w - z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_b
  have heq : z - (z + (t₀ : ℂ) * (w - z)) = -(t₀ : ℂ) * (w - z) := by ring
  rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀_mem.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.2).trans hw_d

open Classical in
/-- Main `(MT2)` boundary-layer bound: whenever `z ∈ closure Ω` is within `16 d` of `∂Ω`
    (with `d ≤ r_bd` and `K d ≥ 1`), `|B U z - h| ≤ (1 / 2) log(K d) + C_bd`. -/
lemma mt2_boundary_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C_g : ℝ} (hCg : 0 < C_g) :
    ∃ (r_bd C_bd : ℝ), 0 < r_bd ∧ 1 ≤ C_bd ∧
      ∀ {K h d : ℝ} {U : Field} {z : ℂ},
        1 ≤ K → 0 < h → 0 < d → d ≤ r_bd → 1 ≤ K * d →
        hMin Ω K h U →
        (∀ w ∈ closure Ω, ‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 ≤ (C_g * K) ^ 2) →
        z ∈ closure Ω → ¬ Metric.closedBall z (16 * d) ⊆ Ω →
        |B U z - h| ≤ (1 / 2) * Real.log (K * d) + C_bd := by
  obtain ⟨C_r, hCr_pos, hCr⟩ := exists_ramp_deriv_bound
  obtain ⟨charts, r_min, _ρ_min, δ_min, _M_max, hr_min, _hρ_min, hδ_min, _hM_max, hcharts, hcover⟩ :=
    exists_fermi_cover hΩ
  let r_bd : ℝ := min (r_min / 256) (δ_min / 256)
  let C_bd : ℝ := max (16 * C_g) (16 * C_r ^ 2 + 12 * C_r * C_g + 2 * C_g + 275)
  refine ⟨r_bd, C_bd, lt_min (by positivity) (by positivity), ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 16 * C_r ^ 2 + 12 * C_r * C_g + 2 * C_g + 275 := by nlinarith only [hCg, hCr_pos]
    exact h1.trans (le_max_right _ _)
  intro K h d U z hK _hh hd hd_le hKd hm hgrad hz hnot_ball
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK
  have hd_rmin : d ≤ r_min / 256 := hd_le.trans (min_le_left _ _)
  have hd_δmin : d ≤ δ_min / 256 := hd_le.trans (min_le_right _ _)
  have hnot_rmin : ¬ Metric.closedBall z r_min ⊆ Ω := fun hsub =>
    hnot_ball ((Metric.closedBall_subset_closedBall (by linarith only [hd_rmin, hr_min])).trans hsub)
  have hch_ex : ∃ c ∈ charts, z ∈ Metric.ball c.p₀ (c.r_cov / 2) :=
    (hcover z hz).resolve_left hnot_rmin
  obtain ⟨c, hc_mem, hz_b⟩ := hch_ex
  obtain ⟨hr_c, _hρ_c, hδ_c, _⟩ := hcharts c hc_mem
  have hz_b' : z ∈ Metric.ball c.p₀ c.r_cov :=
    Metric.ball_subset_ball (by linarith only [c.hr_cov]) hz_b
  obtain ⟨p, hp_mem, hp_eq⟩ := c.hcov z ⟨hz_b', hz⟩
  set s := p.1
  set τ := p.2
  obtain ⟨q, hq_fr, hzq⟩ := exists_frontier_near_of_not_closedBall hΩ hz (by linarith only [hd]) hnot_ball
  have hτ_le : τ ≤ 32 * d := by
    have h1 := c.htau_dist z ⟨hz_b', hz⟩ p hp_mem hp_eq q hq_fr
    linarith only [h1, hzq]
  have hP1 := hP_norm_le_one hΩ hK_pos hm
  have hBfr : ∀ w ∈ frontier Ω, B U w - h = 0 := fun w hw => by linarith only [hB_frontier hΩ hK_pos hm w hw]
  have hBgrad : ∀ w ∈ Ω, dx (fun u => B U u - h) w ^ 2 + dy (fun u => B U u - h) w ^ 2 ≤ (C_g * K) ^ 2 := by
    intro w hw
    rw [show dx (fun u => B U u - h) w = dx (B U) w from by dsimp [dx]; exact deriv_sub_const h,
        show dy (fun u => B U u - h) w = dy (B U) w from by dsimp [dy]; exact deriv_sub_const h,
        hdx_B hΩ hK_pos hm w (subset_closure hw), hdy_B hΩ hK_pos hm w (subset_closure hw)]
    have h1 : (-(starRingEnd ℂ (U.1 w) * covY U w).im) ^ 2 ≤ ‖covY U w‖ ^ 2 := by
      rw [neg_sq]
      calc _ ≤ ‖starRingEnd ℂ (U.1 w) * covY U w‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖U.1 w‖ ^ 2 * ‖covY U w‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covY U w‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hP1 w (subset_closure hw), norm_nonneg (U.1 w)]) (sq_nonneg _)
        _ = _ := one_mul _
    have h2 : (starRingEnd ℂ (U.1 w) * covX U w).im ^ 2 ≤ ‖covX U w‖ ^ 2 := by
      calc _ ≤ ‖starRingEnd ℂ (U.1 w) * covX U w‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖U.1 w‖ ^ 2 * ‖covX U w‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ 1 * ‖covX U w‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hP1 w (subset_closure hw), norm_nonneg (U.1 w)]) (sq_nonneg _)
        _ = _ := one_mul _
    linarith only [h1, h2, hgrad w (subset_closure hw)]
  by_cases hτ_small : τ ≤ 16 / K
  · have hYlip := zero_ext_lipschitz hΩ.1 (by positivity : 0 ≤ C_g * K)
      ((contDiff_B hm.1).sub contDiff_const) hBfr hBgrad
    let q₀ : ℂ := c.Psi (s, 0)
    have hq₀_fr : q₀ ∈ frontier Ω := c.hmem_fr s ⟨by linarith only [hp_mem.1.1, c.hρ], by linarith only [hp_mem.1.2, c.hρ]⟩
    have hzq₀ : ‖z - q₀‖ = τ := by
      have heq : z - q₀ = (τ : ℂ) * c.nu s := by rw [← hp_eq]; dsimp [q₀, FermiChart.Psi, s, τ]; simp
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp_mem.2.1, c.nu_norm s, mul_one]
    have hYz : (if z ∈ Ω then B U z - h else 0) = B U z - h := by
      by_cases hmem : z ∈ Ω
      · exact ite_eq_left hmem
      · rw [ite_eq_right hmem, hBfr z ⟨hz, fun h' => hmem (interior_subset h')⟩]
    have hYq₀ : (if q₀ ∈ Ω then B U q₀ - h else 0) = 0 := by
      by_cases hmem : q₀ ∈ Ω
      · rw [ite_eq_left hmem, hBfr q₀ hq₀_fr]
      · exact ite_eq_right hmem
    have hlip := hYlip z q₀
    dsimp only at hlip
    rw [hYz, hYq₀, sub_zero, hzq₀] at hlip
    have hbd : C_g * K * τ ≤ 16 * C_g := by
      calc C_g * K * τ ≤ C_g * K * (16 / K) := mul_le_mul_of_nonneg_left hτ_small (by positivity)
        _ = 16 * C_g := by field_simp [hK_pos.ne']
    have hlog_nn : 0 ≤ Real.log (K * d) := Real.log_nonneg hKd
    have hC1 : 16 * C_g ≤ C_bd := le_max_left _ _
    linarith only [hlip, hbd, hlog_nn, hC1]
  · push Not at hτ_small
    have hτ_pos : 0 < τ := lt_trans (by positivity) hτ_small
    have hτ_δ : τ ≤ c.δ / 2 := hp_mem.2.2
    have hτ_rc : τ ≤ c.r_cov / 8 := by linarith only [hτ_le, hd_rmin, hr_c]
    have hz_b_eq : c.Psi (s, τ) ∈ Metric.ball c.p₀ (c.r_cov / 2) := by rwa [show (s, τ) = p from rfl, hp_eq]
    obtain ⟨hzz', hy_ext⟩ := fermi_mirror_dist c hp_mem.1 hτ_pos hτ_δ hτ_rc hz_b_eq
    set y := c.Psi (s, -τ)
    have hzz'_eq : ‖z - y‖ = 2 * τ := by rw [← hp_eq]; exact hzz'
    have hd_xy : 16 / K < ‖z - y‖ := by rw [hzz'_eq]; linarith only [hτ_small, show (0 : ℝ) < 16 / K by positivity]
    have hy_ext' : ∀ w ∈ Ω, ‖z - y‖ / 8 ≤ ‖w - y‖ := fun w hw => by
      rw [hzz'_eq, show 2 * τ / 8 = τ / 4 by ring]; exact hy_ext w hw
    have hhalf := exterior_pole_half_log_bound hΩ hCg hCr_pos hCr hK hm hgrad hz hd_xy hy_ext'
    have hlog_le : (1 / 2) * Real.log (K * ‖z - y‖) ≤ (1 / 2) * Real.log (K * d) + 3 := by
      have h1 : K * ‖z - y‖ ≤ 64 * (K * d) := by rw [hzz'_eq]; nlinarith only [hτ_le, hK_pos]
      have h2 : Real.log (K * ‖z - y‖) ≤ Real.log (64 * (K * d)) :=
        Real.log_le_log (mul_pos hK_pos (by linarith only [hzz'_eq, hτ_pos])) h1
      have h2' : Real.log (64 * (K * d)) = Real.log 64 + Real.log (K * d) :=
        Real.log_mul (by norm_num) (mul_pos hK_pos hd).ne'
      have h64 : Real.log 64 ≤ 6 := by
        have hlt : (64 : ℝ) ≤ Real.exp 6 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 6
          rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
        exact (Real.log_le_log (by norm_num) hlt).trans_eq (Real.log_exp 6)
      linarith only [h2, h2', h64]
    have hC2 : 16 * C_r ^ 2 + 12 * C_r * C_g + 2 * C_g + 270 + 3 ≤ C_bd :=
      (by linarith only : 16 * C_r ^ 2 + 12 * C_r * C_g + 2 * C_g + 270 + 3 ≤
        16 * C_r ^ 2 + 12 * C_r * C_g + 2 * C_g + 275).trans (le_max_right _ _)
    linarith only [hhalf, hlog_le, hC2]

end GeoSampleMI1
