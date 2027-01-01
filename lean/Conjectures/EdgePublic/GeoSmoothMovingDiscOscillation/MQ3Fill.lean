import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Interior
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexBounds

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Smooth radial cutoff on the disc around `α`: `0` for `‖w - α‖ ≤ 1 / (2 Q)`,
    `1` for `‖w - α‖ ≥ 1 / Q`, in `[0, 1]`, with `|∇ ρ| ≤ 3 C_r Q`. -/
noncomputable def holeCut (Q : ℝ) (α w : ℂ) : ℝ :=
  ramp ((4 * Q ^ 2 * ‖w - α‖ ^ 2 - 1) / 3)

lemma contDiff_holeCut (Q : ℝ) (α : ℂ) : ContDiff ℝ smTop (holeCut Q α) := by
  have heq : holeCut Q α = fun w => ramp ((4 * Q ^ 2 * ((w.re - α.re) ^ 2 + (w.im - α.im) ^ 2) - 1) / 3) :=
    funext fun w => by dsimp [holeCut]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [heq]
  exact contDiff_ramp.comp (((contDiff_const.mul
    (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
     ((Complex.imCLM.contDiff.sub contDiff_const).pow 2))).sub contDiff_const).div_const 3)

lemma holeCut_mem_Icc (Q : ℝ) (α w : ℂ) : holeCut Q α w ∈ Set.Icc (0 : ℝ) 1 :=
  ramp_mem_Icc _

lemma holeCut_zero_of_le {Q : ℝ} (hQ : 0 < Q) (α w : ℂ) (hw : ‖w - α‖ ≤ 1 / (2 * Q)) :
    holeCut Q α w = 0 := by
  apply ramp_zero_of_nonpos
  have h1 : 4 * Q ^ 2 * ‖w - α‖ ^ 2 ≤ 1 := by
    have : ‖w - α‖ ^ 2 ≤ (1 / (2 * Q)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h2 : 4 * Q ^ 2 * (1 / (2 * Q)) ^ 2 = 1 := by field_simp [hQ.ne']; ring
    nlinarith only [this, h2, sq_nonneg Q]
  linarith only [h1]

lemma holeCut_one_of_ge {Q : ℝ} (hQ : 0 < Q) (α w : ℂ) (hw : 1 / Q ≤ ‖w - α‖) :
    holeCut Q α w = 1 := by
  apply ramp_one_of_ge_one
  have h1 : 1 ≤ Q ^ 2 * ‖w - α‖ ^ 2 := by
    have : (1 / Q) ^ 2 ≤ ‖w - α‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
    have h2 : Q ^ 2 * (1 / Q) ^ 2 = 1 := by field_simp [hQ.ne']
    nlinarith only [this, h2, sq_nonneg Q]
  linarith only [h1]

lemma holeCut_grad_bound {Q C_r : ℝ} (hQ : 0 < Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r) (α w : ℂ) :
    |dx (holeCut Q α) w| ≤ 3 * C_r * Q ∧ |dy (holeCut Q α) w| ≤ 3 * C_r * Q := by
  have hCr_nn : 0 ≤ C_r := (abs_nonneg _).trans (hCr 0)
  by_cases hgt : 1 / Q < ‖w - α‖
  · have hev : holeCut Q α =ᶠ[𝓝 w] fun _ => 1 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds w (sub_pos.mpr hgt)) fun z hz => by
        have hzw : ‖z - w‖ < ‖w - α‖ - 1 / Q := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have ht : ‖w - α‖ ≤ ‖z - α‖ + ‖z - w‖ := by
          calc ‖w - α‖ = ‖(z - α) - (z - w)‖ := by congr 1; ring
            _ ≤ _ := norm_sub_le _ _
        exact holeCut_one_of_ge hQ α z (by linarith only [hzw, ht])
    have hx : dx (holeCut Q α) w = 0 := by
      have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
        simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
      dsimp only [dx]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev htx)).trans (deriv_const 0 1)
    have hy : dy (holeCut Q α) w = 0 := by
      have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
        have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
      dsimp only [dy]; exact (Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev hty)).trans (deriv_const 0 1)
    simp [hx, hy]; positivity
  have hle : ‖w - α‖ ≤ 1 / Q := not_lt.mp hgt
  have hsq : ∀ c : ℝ, HasDerivAt (fun t : ℝ => (c + t) ^ 2) (2 * c) 0 := fun c => by
    have h1 : HasDerivAt (fun t : ℝ => c + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add c
    exact (h1.pow 2).congr_deriv (by ring)
  let u := (4 * Q ^ 2 * ‖w - α‖ ^ 2 - 1) / 3
  have hns : ∀ z : ℂ, ‖z - α‖ ^ 2 = (z.re - α.re) ^ 2 + (z.im - α.im) ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hx : dx (holeCut Q α) w = deriv ramp u * (8 * Q ^ 2 * (w.re - α.re) / 3) := by
    have hf : (fun t : ℝ => (4 * Q ^ 2 * ‖w + (t : ℂ) - α‖ ^ 2 - 1) / 3) =
        fun t => (4 * Q ^ 2 * ((w.re - α.re + t) ^ 2 + (w.im - α.im) ^ 2) - 1) / 3 := funext fun t => by
      rw [hns]; simp [add_sub_right_comm]
    have hd : HasDerivAt (fun t => (4 * Q ^ 2 * ((w.re - α.re + t) ^ 2 + (w.im - α.im) ^ 2) - 1) / 3)
        (8 * Q ^ 2 * (w.re - α.re) / 3) 0 :=
      ((((hsq (w.re - α.re)).add_const _).const_mul (4 * Q ^ 2)).sub_const 1).div_const 3 |>.congr_deriv (by ring)
    have hval : (4 * Q ^ 2 * ((w.re - α.re + 0) ^ 2 + (w.im - α.im) ^ 2) - 1) / 3 = u := by
      dsimp [u]; rw [hns w]; simp
    have hcomp := (contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt.comp 0 hd
    dsimp [dx, holeCut]; rw [show (fun t : ℝ => ramp ((4 * Q ^ 2 * ‖w + (t : ℂ) - α‖ ^ 2 - 1) / 3)) =
      fun t => ramp ((4 * Q ^ 2 * ((w.re - α.re + t) ^ 2 + (w.im - α.im) ^ 2) - 1) / 3) from
      funext fun t => congrArg ramp (congrFun hf t)]
    exact hcomp.deriv.trans (by rw [hval])
  have hy : dy (holeCut Q α) w = deriv ramp u * (8 * Q ^ 2 * (w.im - α.im) / 3) := by
    have hf : (fun t : ℝ => (4 * Q ^ 2 * ‖w + Complex.I * (t : ℂ) - α‖ ^ 2 - 1) / 3) =
        fun t => (4 * Q ^ 2 * ((w.re - α.re) ^ 2 + (w.im - α.im + t) ^ 2) - 1) / 3 := funext fun t => by
      rw [hns]; simp [add_sub_right_comm]
    have hd : HasDerivAt (fun t => (4 * Q ^ 2 * ((w.re - α.re) ^ 2 + (w.im - α.im + t) ^ 2) - 1) / 3)
        (8 * Q ^ 2 * (w.im - α.im) / 3) 0 :=
      ((((hsq (w.im - α.im)).const_add _).const_mul (4 * Q ^ 2)).sub_const 1).div_const 3 |>.congr_deriv (by ring)
    have hval : (4 * Q ^ 2 * ((w.re - α.re) ^ 2 + (w.im - α.im + 0) ^ 2) - 1) / 3 = u := by
      dsimp [u]; rw [hns w]; simp
    have hcomp := (contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt.comp 0 hd
    dsimp [dy, holeCut]; rw [show (fun t : ℝ => ramp ((4 * Q ^ 2 * ‖w + Complex.I * (t : ℂ) - α‖ ^ 2 - 1) / 3)) =
      fun t => ramp ((4 * Q ^ 2 * ((w.re - α.re) ^ 2 + (w.im - α.im + t) ^ 2) - 1) / 3) from
      funext fun t => congrArg ramp (congrFun hf t)]
    exact hcomp.deriv.trans (by rw [hval])
  have hqr : Q * ‖w - α‖ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hle hQ.le
    rw [mul_one_div_cancel hQ.ne'] at this; exact this
  constructor
  · rw [hx, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (pow_pos hQ 2), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hr := (Complex.abs_re_le_norm (w - α))
    calc |deriv ramp u| * (8 * Q ^ 2 * |w.re - α.re| / 3)
        ≤ C_r * (8 * Q ^ 2 * ‖w - α‖ / 3) :=
          mul_le_mul (hCr u) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by norm_num))
            (by positivity) hCr_nn
      _ ≤ 3 * C_r * Q := by
          have : 8 * Q ^ 2 * ‖w - α‖ / 3 = (8 / 3) * Q * (Q * ‖w - α‖) := by ring
          rw [this]; nlinarith only [hqr, hCr_nn, hQ, mul_nonneg hCr_nn hQ.le]
  · rw [hy, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (pow_pos hQ 2), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hi := (Complex.abs_im_le_norm (w - α))
    calc |deriv ramp u| * (8 * Q ^ 2 * |w.im - α.im| / 3)
        ≤ C_r * (8 * Q ^ 2 * ‖w - α‖ / 3) :=
          mul_le_mul (hCr u) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by norm_num))
            (by positivity) hCr_nn
      _ ≤ 3 * C_r * Q := by
          have : 8 * Q ^ 2 * ‖w - α‖ / 3 = (8 / 3) * Q * (Q * ‖w - α‖) := by ring
          rw [this]; nlinarith only [hqr, hCr_nn, hQ, mul_nonneg hCr_nn hQ.le]

/-- Ray projection parameter `t_α(w) > 0` such that `‖α + t_α(w) (w - α)‖ = 1`. -/
noncomputable def rayT (α w : ℂ) : ℝ :=
  let v := w - α
  let c := α.re * v.re + α.im * v.im
  let s := c ^ 2 + (1 - ‖α‖ ^ 2) * ‖v‖ ^ 2
  (-c + Real.sqrt s) / ‖v‖ ^ 2

/-- Ray projection `π_α(w) = α + rayT α w * (w - α)` onto the unit circle from `α ∈ closedBall 0 (1/4)`. -/
noncomputable def rayProj (α w : ℂ) : ℂ :=
  α + (rayT α w : ℂ) * (w - α)

/-- Smooth regularized ray projection `R_α(w) = holeCut Q α w * rayProj α w` (smooth on all of `ℂ`). -/
noncomputable def regRet (Q : ℝ) (α w : ℂ) : ℂ :=
  (holeCut Q α w : ℂ) * rayProj α w

lemma ray_disc_pos {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hne : w ≠ α) :
    let v := w - α
    let c := α.re * v.re + α.im * v.im
    (15 / 16) * ‖v‖ ^ 2 ≤ c ^ 2 + (1 - ‖α‖ ^ 2) * ‖v‖ ^ 2 := by
  intro v c
  have h1 : ‖α‖ ^ 2 ≤ 1 / 16 := by nlinarith only [hα, norm_nonneg α]
  nlinarith only [h1, sq_nonneg c, sq_nonneg ‖v‖]

lemma rayProj_norm_eq_one {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hne : w ≠ α) :
    ‖rayProj α w‖ = 1 := by
  set v := w - α
  set c := α.re * v.re + α.im * v.im
  set s := c ^ 2 + (1 - ‖α‖ ^ 2) * ‖v‖ ^ 2
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hs_nn : 0 ≤ s := le_trans (by positivity) (ray_disc_pos hα hne)
  have ht_quad : ‖v‖ ^ 2 * rayT α w ^ 2 + 2 * c * rayT α w + (‖α‖ ^ 2 - 1) = 0 := by
    have hrt : rayT α w = (-c + Real.sqrt s) / ‖v‖ ^ 2 := by
      dsimp only [rayT, c, s, v]
    rw [hrt]
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_nn
    field_simp [hv2.ne']
    have h0 : (-c + Real.sqrt s) ^ 2 + 2 * c * (-c + Real.sqrt s) + ‖v‖ ^ 2 * (‖α‖ ^ 2 - 1) = 0 := by
      nlinarith only [hsq, show s = c ^ 2 + (1 - ‖α‖ ^ 2) * ‖v‖ ^ 2 from rfl]
    rw [show (-c + Real.sqrt s) * (-c + Real.sqrt s + c * 2) = (-c + Real.sqrt s) ^ 2 + 2 * c * (-c + Real.sqrt s) by ring,
        div_add' _ _ _ hv2.ne', div_eq_zero_iff]
    left; linarith only [h0]
  have hns : ‖rayProj α w‖ ^ 2 = 1 := by
    dsimp [rayProj]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hvn : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have han : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    nlinarith only [ht_quad, hvn, han, show c = α.re * v.re + α.im * v.im from rfl]
  nlinarith only [hns, norm_nonneg (rayProj α w)]

lemma rayProj_of_norm_eq_one {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hw : ‖w‖ = 1) :
    rayProj α w = w := by
  have hne : w ≠ α := fun h => by rw [h] at hw; linarith only [hw, hα]
  set v := w - α
  set c := α.re * v.re + α.im * v.im
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hc_pos : 0 < c + ‖v‖ ^ 2 := by
    have h1 : ‖w‖ ^ 2 = ‖α‖ ^ 2 + 2 * c + ‖v‖ ^ 2 := by
      have : w = α + v := by dsimp [v]; ring
      conv_lhs => rw [this]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      dsimp [c]; ring
    have h2 : 1 - ‖α‖ ^ 2 = 2 * c + ‖v‖ ^ 2 := by rw [hw] at h1; linarith only [h1]
    have h3 : ‖α‖ ^ 2 ≤ 1 / 16 := by nlinarith only [hα, norm_nonneg α]
    linarith only [h2, h3, hv2]
  have hs_eq : c ^ 2 + (1 - ‖α‖ ^ 2) * ‖v‖ ^ 2 = (c + ‖v‖ ^ 2) ^ 2 := by
    have h1 : ‖w‖ ^ 2 = ‖α‖ ^ 2 + 2 * c + ‖v‖ ^ 2 := by
      have : w = α + v := by dsimp [v]; ring
      conv_lhs => rw [this]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      dsimp [c]; ring
    rw [hw] at h1; nlinarith only [h1]
  have ht1 : rayT α w = 1 := by
    have hrt : rayT α w = (-c + Real.sqrt (c ^ 2 + (1 - ‖α‖ ^ 2) * ‖v‖ ^ 2)) / ‖v‖ ^ 2 := by
      dsimp only [rayT, c, v]
    have hvne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    rw [hrt, hs_eq, Real.sqrt_sq hc_pos.le]
    field_simp [hvne]; ring
  dsimp [rayProj]; rw [ht1]; simp

lemma contDiffAt_rayProj {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hne : w ≠ α) :
    ContDiffAt ℝ smTop (rayProj α) w := by
  have hv_cd : ContDiff ℝ smTop (fun z : ℂ => z - α) := contDiff_id.sub contDiff_const
  have hc_cd : ContDiff ℝ smTop (fun z : ℂ => α.re * (z - α).re + α.im * (z - α).im) :=
    (contDiff_const.mul (Complex.reCLM.contDiff.comp hv_cd)).add
    (contDiff_const.mul (Complex.imCLM.contDiff.comp hv_cd))
  have hvn_cd : ContDiff ℝ smTop (fun z : ℂ => ‖z - α‖ ^ 2) := by
    have heq : (fun z : ℂ => ‖z - α‖ ^ 2) = fun z => (z - α).re ^ 2 + (z - α).im ^ 2 :=
      funext fun z => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hv_cd).pow 2).add ((Complex.imCLM.contDiff.comp hv_cd).pow 2)
  have hs_cd : ContDiff ℝ smTop (fun z : ℂ =>
      (α.re * (z - α).re + α.im * (z - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖z - α‖ ^ 2) :=
    (hc_cd.pow 2).add (contDiff_const.mul hvn_cd)
  have hs_pos : 0 < (α.re * (w - α).re + α.im * (w - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖w - α‖ ^ 2 :=
    lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2))
      (ray_disc_pos hα hne)
  have hsqrt_cd : ContDiffAt ℝ smTop Real.sqrt
      ((α.re * (w - α).re + α.im * (w - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖w - α‖ ^ 2) := by
    change ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt _
    exact contDiffAt_infty.mpr fun _ => Real.contDiffAt_sqrt hs_pos.ne'
  have ht_cd : ContDiffAt ℝ smTop (rayT α) w :=
    ((hc_cd.neg.contDiffAt).add (hsqrt_cd.comp w hs_cd.contDiffAt)).div hvn_cd.contDiffAt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  exact contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp w ht_cd).mul hv_cd.contDiffAt)

lemma contDiff_regRet {Q : ℝ} (hQ : 0 < Q) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4) :
    ContDiff ℝ smTop (regRet Q α) :=
  contDiff_iff_contDiffAt.mpr fun w => by
    by_cases hb : ‖w - α‖ < 1 / (2 * Q)
    · have hev : regRet Q α =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds w (sub_pos.mpr hb)) fun z hz => by
          have hzw : ‖z - w‖ < 1 / (2 * Q) - ‖w - α‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have ht : ‖z - α‖ ≤ ‖w - α‖ + ‖z - w‖ := by
            calc ‖z - α‖ = ‖(w - α) + (z - w)‖ := by congr 1; ring
              _ ≤ _ := norm_add_le _ _
          simp [regRet, holeCut_zero_of_le hQ α z (by linarith only [hzw, ht])]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : w ≠ α := fun h => by rw [h, sub_self, norm_zero] at hb; exact hb (by positivity)
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_holeCut Q α)).contDiffAt.mul (contDiffAt_rayProj hα hne)

lemma regRet_norm_le_one {Q : ℝ} {α : ℂ} (hα : ‖α‖ ≤ 1 / 4) (w : ℂ) :
    ‖regRet Q α w‖ ≤ 1 := by
  by_cases hne : w = α
  · subst hne; simp [regRet, holeCut, ramp_zero_of_nonpos (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
  · dsimp [regRet]
    rw [norm_mul, Complex.norm_of_nonneg (holeCut_mem_Icc Q α w).1, rayProj_norm_eq_one hα hne, mul_one]
    exact (holeCut_mem_Icc Q α w).2

lemma regRet_one {Q : ℝ} (hQ : 4 ≤ Q) {α : ℂ} (hα : ‖α‖ ≤ 1 / 4) :
    regRet Q α 1 = 1 := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hd : 1 / Q ≤ ‖(1 : ℂ) - α‖ := by
    have h1 : 1 - ‖α‖ ≤ ‖(1 : ℂ) - α‖ := by
      have := norm_sub_norm_le (1 : ℂ) α; simpa using this
    have h2 : 1 / Q ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
    linarith only [h1, hα, h2]
  dsimp [regRet]
  rw [holeCut_one_of_ge hQ_pos α 1 hd, rayProj_of_norm_eq_one hα (by simp)]; simp

lemma regRet_dist_le {Q : ℝ} (hQ : 4 ≤ Q) {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hw : ‖w‖ ≤ 1) :
    ‖regRet Q α w - w‖ ≤ 2 * (1 - ‖w‖ ^ 2) := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  by_cases hsmall : ‖w - α‖ < 1 / Q
  · have hwn : ‖w‖ ≤ 1 / 2 := by
      have ht : ‖w‖ ≤ ‖w - α‖ + ‖α‖ := by
        calc ‖w‖ = ‖(w - α) + α‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have : 1 / Q ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
      linarith only [ht, hsmall, hα, this]
    calc ‖regRet Q α w - w‖ ≤ ‖regRet Q α w‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 2 := add_le_add (regRet_norm_le_one hα w) hwn
      _ ≤ 2 * (1 - ‖w‖ ^ 2) := by nlinarith only [hwn, norm_nonneg w]
  · have hge : 1 / Q ≤ ‖w - α‖ := not_lt.mp hsmall
    have hne : w ≠ α := fun h => by rw [h, sub_self, norm_zero] at hge; linarith only [hge, show (0 : ℝ) < 1 / Q by positivity]
    dsimp [regRet]; rw [holeCut_one_of_ge hQ_pos α w hge]; simp only [Complex.ofReal_one, one_mul]
    set v := w - α
    set d := ‖v‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set c := α.re * v.re + α.im * v.im
    set s := c ^ 2 + (1 - ‖α‖ ^ 2) * d ^ 2
    set lam := d * rayT α w
    have hlam_eq : lam = (-c + Real.sqrt s) / d := by
      have hrt : rayT α w = (-c + Real.sqrt s) / d ^ 2 := by
        dsimp only [rayT, c, s, d, v]
      rw [show lam = d * rayT α w from rfl, hrt]; field_simp [hd_pos.ne']
    have hs_lo : (15 / 16) * d ^ 2 ≤ s := ray_disc_pos hα hne
    have hs_sqrt_lo : (3 / 4) * d ≤ Real.sqrt s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 4) * d)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hs_lo, sq_nonneg d])
    have hc_le : |c| ≤ (1 / 4) * d := by
      have hcs : c ^ 2 ≤ ‖α‖ ^ 2 * d ^ 2 := by
        have hvn : d ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have han : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        dsimp [c]; nlinarith only [sq_nonneg (α.re * v.im - α.im * v.re), hvn, han]
      have hα2 : ‖α‖ ^ 2 ≤ 1 / 16 := by nlinarith only [hα, norm_nonneg α]
      have : c ^ 2 ≤ ((1 / 4) * d) ^ 2 := by nlinarith only [hcs, hα2, sq_nonneg d]
      nlinarith only [this, abs_nonneg c, sq_abs c, hd_pos]
    have hden_eq : (lam - d) * (lam + d + 2 * c / d) = 1 - ‖w‖ ^ 2 := by
      have h1 : ‖rayProj α w‖ ^ 2 = 1 := by rw [rayProj_norm_eq_one hα hne, one_pow]
      have h2 : ‖rayProj α w‖ ^ 2 = ‖α‖ ^ 2 + 2 * (lam / d) * c + lam ^ 2 := by
        have : rayProj α w = α + (lam / d : ℝ) • v := by
          dsimp only [rayProj, lam]
          rw [Complex.real_smul, mul_div_cancel_left₀ _ hd_pos.ne']
        rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hvn : d ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have han : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        dsimp [c]; field_simp [hd_pos.ne']; nlinarith only [hvn, han]
      have h3 : ‖w‖ ^ 2 = ‖α‖ ^ 2 + 2 * c + d ^ 2 := by
        have : w = α + v := by dsimp [v]; ring
        conv_lhs => rw [this]
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
        dsimp [c, d]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      calc (lam - d) * (lam + d + 2 * c / d)
          = (‖α‖ ^ 2 + 2 * (lam / d) * c + lam ^ 2) - (‖α‖ ^ 2 + 2 * c + d ^ 2) := by
            field_simp [hd_pos.ne']; ring
        _ = 1 - ‖w‖ ^ 2 := by rw [← h2, ← h3, h1]
    have hfac_lo : 1 / 2 ≤ lam + d + 2 * c / d := by
      have hsum : (lam + d + 2 * c / d) = (lam + c / d) + c / d + d := by ring
      have : 1 / 2 ≤ lam + c / d + c / d := by
        have hlam_c : lam + c / d = Real.sqrt s / d := by rw [hlam_eq]; ring
        have hlo1 : 3 / 4 ≤ Real.sqrt s / d := (le_div_iff₀ hd_pos).mpr hs_sqrt_lo
        have hlo2 : -(1 / 4) ≤ c / d := (le_div_iff₀ hd_pos).mpr (by linarith only [(abs_le.mp hc_le).1])
        linarith only [hlam_c, hlo1, hlo2]
      linarith only [hsum, this, hd_pos]
    have hdiff_eq : ‖rayProj α w - w‖ = |lam - d| := by
      have : rayProj α w - w = ((rayT α w - 1 : ℝ) : ℂ) * v := by dsimp [rayProj, v]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, show |rayT α w - 1| * d = |(rayT α w - 1) * d| by
        rw [abs_mul, abs_of_pos hd_pos]]
      congr 1; dsimp [lam]; ring
    rw [hdiff_eq]
    have hnn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith only [hw, norm_nonneg w]
    have hge_d : d ≤ lam := by
      by_contra hlt; push Not at hlt
      have : (lam - d) * (lam + d + 2 * c / d) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (by linarith only [hfac_lo])
      linarith only [hden_eq, hnn, this]
    rw [abs_of_nonneg (sub_nonneg.mpr hge_d)]
    nlinarith only [hden_eq, hfac_lo, hge_d]

private lemma rayT_hasFDerivAt {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hne : w ≠ α) :
    let v := w - α
    let d := ‖v‖
    let c := α.re * v.re + α.im * v.im
    let s := c ^ 2 + (1 - ‖α‖ ^ 2) * d ^ 2
    let L_c : ℂ →L[ℝ] ℝ := α.re • Complex.reCLM + α.im • Complex.imCLM
    let L_vn : ℂ →L[ℝ] ℝ := (2 * v.re) • Complex.reCLM + (2 * v.im) • Complex.imCLM
    let L_s : ℂ →L[ℝ] ℝ := (2 * c) • L_c + (1 - ‖α‖ ^ 2) • L_vn
    let L_t : ℂ →L[ℝ] ℝ := (1 / d ^ 2) • (-L_c + (1 / (2 * Real.sqrt s)) • L_s) - (rayT α w / d ^ 2) • L_vn
    HasFDerivAt (rayT α) L_t w := by
  intro v d c s L_c L_vn L_s L_t
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) (ray_disc_pos hα hne)
  have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hfd_v : HasFDerivAt (fun z : ℂ => z - α) (ContinuousLinearMap.id ℝ ℂ) w := (hasFDerivAt_id w).sub_const α
  have hfd_c : HasFDerivAt (fun z : ℂ => α.re * (z - α).re + α.im * (z - α).im) L_c w :=
    (((Complex.reCLM.hasFDerivAt.comp w hfd_v).const_mul α.re).add
     ((Complex.imCLM.hasFDerivAt.comp w hfd_v).const_mul α.im)).congr_fderiv (by ext h; simp [L_c])
  have hfd_vn : HasFDerivAt (fun z : ℂ => ‖z - α‖ ^ 2) L_vn w := by
    have heq : (fun z : ℂ => ‖z - α‖ ^ 2) = fun z => (z - α).re ^ 2 + (z - α).im ^ 2 :=
      funext fun z => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    refine (((Complex.reCLM.hasFDerivAt.comp w hfd_v).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp w hfd_v).pow 2)).congr_fderiv ?_
    ext h
    simp only [L_vn, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, v, Complex.sub_re, Complex.sub_im,
      Function.comp_apply]
    ring
  have hfd_s : HasFDerivAt (fun z : ℂ => (α.re * (z - α).re + α.im * (z - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖z - α‖ ^ 2) L_s w :=
    ((hfd_c.pow 2).add (hfd_vn.const_mul (1 - ‖α‖ ^ 2))).congr_fderiv (by
      ext h
      simp only [L_s, L_c, L_vn, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
        c, v, Complex.sub_re, Complex.sub_im]
      ring)
  have hsq_fd : HasFDerivAt
      (fun z : ℂ => Real.sqrt ((α.re * (z - α).re + α.im * (z - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖z - α‖ ^ 2))
      ((1 / (2 * Real.sqrt s)) • L_s) w := by
    have hd_sq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs_pos.ne'
    have hf_sq : HasFDerivAt Real.sqrt ((1 / (2 * Real.sqrt s)) • ContinuousLinearMap.id ℝ ℝ) s :=
      hd_sq.hasFDerivAt.congr_fderiv (by ext; simp [smul_eq_mul, mul_comm])
    exact (hf_sq.comp w hfd_s).congr_fderiv (by ext h; simp [smul_apply, smul_eq_mul])
  have hnum := hfd_c.neg.add hsq_fd
  have hinv_fd : HasFDerivAt (fun z : ℂ => (‖z - α‖ ^ 2)⁻¹) ((-((d ^ 2) ^ 2)⁻¹) • L_vn) w := by
    have hne_d2 : ‖w - α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hd_i : HasDerivAt (fun r : ℝ => r⁻¹) (-((‖w - α‖ ^ 2) ^ 2)⁻¹) (‖w - α‖ ^ 2) := hasDerivAt_inv hne_d2
    have hcomp : HasFDerivAt (fun z : ℂ => (‖z - α‖ ^ 2)⁻¹) ((-((‖w - α‖ ^ 2) ^ 2)⁻¹) • L_vn) w :=
      HasDerivAt.comp_hasFDerivAt w hd_i hfd_vn
    exact hcomp
  have hrt : rayT α w = (-c + Real.sqrt s) / d ^ 2 := by dsimp only [rayT, c, s, d, v]
  have heq_f : rayT α = fun z : ℂ =>
      (-(α.re * (z - α).re + α.im * (z - α).im) +
        Real.sqrt ((α.re * (z - α).re + α.im * (z - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖z - α‖ ^ 2)) *
      (‖z - α‖ ^ 2)⁻¹ := funext fun z => by dsimp only [rayT]; rw [div_eq_mul_inv]
  rw [heq_f]
  refine (hnum.mul hinv_fd).congr_fderiv ?_
  ext h
  simp only [L_t, sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul, hrt, one_div,
    Pi.add_apply, Pi.neg_apply]
  have hc1 : α.re * (w - α).re + α.im * (w - α).im = c := rfl
  have hv1 : ‖w - α‖ = d := rfl
  have hs1 : c ^ 2 + (1 - ‖α‖ ^ 2) * d ^ 2 = s := rfl
  rw [hc1, hv1, hs1]
  field_simp [hd_pos.ne', hs_ne]; ring

/-- Derivative bound `‖D(rayProj α)(w)‖ ≤ 8 / ‖w - α‖` for `‖α‖ ≤ 1/4`, `w ≠ α`. -/
lemma rayProj_deriv_bound {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) (hne : w ≠ α) :
    ‖fderiv ℝ (rayProj α) w‖ ≤ 8 / ‖w - α‖ := by
  set v := w - α
  set d := ‖v‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set c := α.re * v.re + α.im * v.im
  set s := c ^ 2 + (1 - ‖α‖ ^ 2) * d ^ 2
  have hs_lo : (15 / 16) * d ^ 2 ≤ s := ray_disc_pos hα hne
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hsq_lo : (3 / 4) * d ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 4) * d)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hs_lo, sq_nonneg d])
  have hc_le : |c| ≤ (1 / 4) * d := by
    have hvn : d ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have han : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hα2 : ‖α‖ ^ 2 ≤ 1 / 16 := by nlinarith only [hα, norm_nonneg α]
    have hcs0 : c ^ 2 ≤ ‖α‖ ^ 2 * d ^ 2 := by
      dsimp [c]; nlinarith only [sq_nonneg (α.re * v.im - α.im * v.re), hvn, han]
    have hcs : c ^ 2 ≤ ((1 / 4) * d) ^ 2 := by nlinarith only [hcs0, hα2, sq_nonneg d]
    nlinarith only [hcs, abs_nonneg c, sq_abs c, hd_pos]
  have hs_hi : Real.sqrt s ≤ (5 / 4) * d := by
    have : s ≤ ((5 / 4) * d) ^ 2 := by
      have : c ^ 2 ≤ (1 / 16) * d ^ 2 := by nlinarith only [hc_le, abs_le.mp hc_le, sq_abs c, hd_pos]
      have h1a : 1 - ‖α‖ ^ 2 ≤ 1 := by linarith only [sq_nonneg ‖α‖]
      nlinarith only [this, h1a, sq_nonneg d]
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by positivity))
  have ht_hi : |rayT α w| ≤ 3 / (2 * d) := by
    have hrt : rayT α w = (-c + Real.sqrt s) / d ^ 2 := by dsimp only [rayT, c, s, d, v]
    rw [hrt]
    have h1 : 0 ≤ -c + Real.sqrt s := by linarith only [hsq_lo, (abs_le.mp hc_le).2, hd_pos]
    have h2 : -c + Real.sqrt s ≤ (3 / 2) * d := by linarith only [hs_hi, (abs_le.mp hc_le).1]
    rw [abs_of_nonneg (div_nonneg h1 (sq_nonneg d)), div_le_div_iff₀ (pow_pos hd_pos 2) (by positivity)]
    nlinarith only [h2, hd_pos]
  -- Explicit directional derivative formula via `rayT_hasFDerivAt`.
  let L_c : ℂ →L[ℝ] ℝ := α.re • Complex.reCLM + α.im • Complex.imCLM
  let L_vn : ℂ →L[ℝ] ℝ := (2 * v.re) • Complex.reCLM + (2 * v.im) • Complex.imCLM
  let L_s : ℂ →L[ℝ] ℝ := (2 * c) • L_c + (1 - ‖α‖ ^ 2) • L_vn
  let L_t : ℂ →L[ℝ] ℝ := (1 / d ^ 2) • (-L_c + (1 / (2 * Real.sqrt s)) • L_s) - (rayT α w / d ^ 2) • L_vn
  have hfd_v : HasFDerivAt (fun z : ℂ => z - α) (ContinuousLinearMap.id ℝ ℂ) w := (hasFDerivAt_id w).sub_const α
  have hfd_t : HasFDerivAt (rayT α) L_t w := rayT_hasFDerivAt hα hne
  have hfd_P : HasFDerivAt (rayProj α) (rayT α w • ContinuousLinearMap.id ℝ ℂ +
      (Complex.ofRealCLM.comp L_t).smulRight v) w := by
    have hm := (Complex.ofRealCLM.hasFDerivAt.comp w hfd_t).mul hfd_v
    exact (hm.const_add α).congr_fderiv (by
      ext h
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
        Complex.real_smul, Function.comp_apply, v]; ring)
  rw [hfd_P.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hLc : |L_c h| ≤ (1 / 4) * ‖h‖ := by
    have h1 : |L_c h| ≤ ‖α‖ * ‖h‖ := by
      have hvn : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have han : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hcs : (L_c h) ^ 2 ≤ (‖α‖ * ‖h‖) ^ 2 := by
        simp only [L_c, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
        nlinarith only [sq_nonneg (α.re * h.im - α.im * h.re), hvn, han]
      have hnn : 0 ≤ ‖α‖ * ‖h‖ := by positivity
      nlinarith only [hcs, abs_nonneg (L_c h), sq_abs (L_c h), hnn]
    exact h1.trans (mul_le_mul_of_nonneg_right hα (norm_nonneg h))
  have hLvn : |L_vn h| ≤ 2 * d * ‖h‖ := by
    have hvn : d ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hhn : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hcs : (L_vn h) ^ 2 ≤ (2 * d * ‖h‖) ^ 2 := by
      simp only [L_vn, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      nlinarith only [sq_nonneg (v.re * h.im - v.im * h.re), hvn, hhn]
    have hnn : 0 ≤ 2 * d * ‖h‖ := by positivity
    nlinarith only [hcs, abs_nonneg (L_vn h), sq_abs (L_vn h), hnn]
  have hLs : |L_s h| ≤ (5 / 2) * d * ‖h‖ := by
    simp only [L_s, add_apply, smul_apply, smul_eq_mul]
    calc |2 * c * L_c h + (1 - ‖α‖ ^ 2) * L_vn h|
        ≤ 2 * |c| * |L_c h| + (1 - ‖α‖ ^ 2) * |L_vn h| := by
          have := abs_add_le (2 * c * L_c h) ((1 - ‖α‖ ^ 2) * L_vn h)
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (by nlinarith only [hα, norm_nonneg α] : 0 ≤ 1 - ‖α‖ ^ 2)] at this
          exact this
      _ ≤ 2 * ((1 / 4) * d) * ((1 / 4) * ‖h‖) + 1 * (2 * d * ‖h‖) := add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by norm_num)) hLc (abs_nonneg _) (by positivity))
            (mul_le_mul (by nlinarith only [sq_nonneg ‖α‖]) hLvn (abs_nonneg _) zero_le_one)
      _ ≤ (5 / 2) * d * ‖h‖ := by nlinarith only [hd_pos, norm_nonneg h]
  have hLt : |L_t h| ≤ 6 / d ^ 2 * ‖h‖ := by
    simp only [L_t, sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have ht1 : |1 / (2 * Real.sqrt s) * L_s h| ≤ 2 * ‖h‖ := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 1 / (2 * Real.sqrt s) * |L_s h|
          ≤ 1 / (2 * ((3 / 4) * d)) * ((5 / 2) * d * ‖h‖) :=
            mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith only [hsq_lo])) hLs (abs_nonneg _) (by positivity)
        _ = (5 / 3) * ‖h‖ := by field_simp [hd_pos.ne']; ring
        _ ≤ 2 * ‖h‖ := by linarith only [norm_nonneg h]
    have ht2 : |rayT α w / d ^ 2 * L_vn h| ≤ 3 / d ^ 2 * ‖h‖ := by
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hd_pos 2)]
      calc |rayT α w| / d ^ 2 * |L_vn h|
          ≤ (3 / (2 * d)) / d ^ 2 * (2 * d * ‖h‖) :=
            mul_le_mul (div_le_div_of_nonneg_right ht_hi (by positivity)) hLvn (abs_nonneg _) (by positivity)
        _ = 3 / d ^ 2 * ‖h‖ := by field_simp [hd_pos.ne']
    calc |1 / d ^ 2 * (-L_c h + 1 / (2 * Real.sqrt s) * L_s h) - rayT α w / d ^ 2 * L_vn h|
        ≤ 1 / d ^ 2 * (|L_c h| + |1 / (2 * Real.sqrt s) * L_s h|) + |rayT α w / d ^ 2 * L_vn h| := by
          have ha := abs_sub (1 / d ^ 2 * (-L_c h + 1 / (2 * Real.sqrt s) * L_s h)) (rayT α w / d ^ 2 * L_vn h)
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / d ^ 2)] at ha
          have hb := abs_add_le (-L_c h) (1 / (2 * Real.sqrt s) * L_s h); rw [abs_neg] at hb
          exact ha.trans (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl)
      _ ≤ 1 / d ^ 2 * ((1 / 4) * ‖h‖ + 2 * ‖h‖) + 3 / d ^ 2 * ‖h‖ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hLc ht1) (by positivity)) ht2
      _ ≤ 6 / d ^ 2 * ‖h‖ := by
          have : 0 ≤ ‖h‖ / d ^ 2 := by positivity
          have heq : 1 / d ^ 2 * ((1 / 4) * ‖h‖ + 2 * ‖h‖) + 3 / d ^ 2 * ‖h‖ = (21 / 4) * (‖h‖ / d ^ 2) := by ring
          rw [heq]; linarith only [this, show 6 / d ^ 2 * ‖h‖ = 6 * (‖h‖ / d ^ 2) by ring]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
    Complex.real_smul]
  calc ‖(rayT α w : ℂ) * h + (L_t h : ℂ) * v‖
      ≤ |rayT α w| * ‖h‖ + |L_t h| * d := by
        have := norm_add_le ((rayT α w : ℂ) * h) ((L_t h : ℂ) * v)
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using this
    _ ≤ (3 / (2 * d)) * ‖h‖ + (6 / d ^ 2 * ‖h‖) * d := add_le_add (mul_le_mul_of_nonneg_right ht_hi (norm_nonneg h)) (mul_le_mul_of_nonneg_right hLt hd_pos.le)
    _ = (15 / 2) * (‖h‖ / d) := by field_simp [hd_pos.ne']; ring
    _ ≤ 8 / d * ‖h‖ := by
        have : 0 ≤ ‖h‖ / d := by positivity
        linarith only [this, show 8 / d * ‖h‖ = 8 * (‖h‖ / d) by ring]

lemma regRet_deriv_bound {Q C_r : ℝ} (hQ : 0 < Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    {α w : ℂ} (hα : ‖α‖ ≤ 1 / 4) :
    ‖fderiv ℝ (regRet Q α) w‖ ≤ (3 * C_r * Real.sqrt 2 + 16) * min Q (‖w - α‖)⁻¹ := by
  have hCr_nn : 0 ≤ C_r := (abs_nonneg _).trans (hCr 0)
  by_cases h1 : ‖w - α‖ < 1 / (2 * Q)
  · have hev : regRet Q α =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds w (sub_pos.mpr h1)) fun z hz => by
        have hzw : ‖z - w‖ < 1 / (2 * Q) - ‖w - α‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have ht : ‖z - α‖ ≤ ‖w - α‖ + ‖z - w‖ := by
          calc ‖z - α‖ = ‖(w - α) + (z - w)‖ := by congr 1; ring
            _ ≤ _ := norm_add_le _ _
        simp [regRet, holeCut_zero_of_le hQ α z (by linarith only [hzw, ht])]
    rw [hev.fderiv_eq, fderiv_const_apply (0 : ℂ), norm_zero]
    positivity
  have hlo : 1 / (2 * Q) ≤ ‖w - α‖ := not_lt.mp h1
  have hne : w ≠ α := fun h => by rw [h, sub_self, norm_zero] at hlo; linarith only [hlo, show (0 : ℝ) < 1 / (2 * Q) by positivity]
  have hd_pos : 0 < ‖w - α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hfd_ρ : HasFDerivAt (holeCut Q α) (fderiv ℝ (holeCut Q α) w) w :=
    ((contDiff_holeCut Q α).differentiable smTop_ne_zero w).hasFDerivAt
  have hfd_π : HasFDerivAt (rayProj α) (fderiv ℝ (rayProj α) w) w :=
    ((contDiffAt_rayProj hα hne).differentiableAt smTop_ne_zero).hasFDerivAt
  have hfd_R := (Complex.ofRealCLM.hasFDerivAt.comp w hfd_ρ).mul hfd_π
  change ‖fderiv ℝ ((Complex.ofRealCLM ∘ holeCut Q α) * rayProj α) w‖ ≤ _
  rw [hfd_R.fderiv]
  obtain ⟨hdx, hdy⟩ := holeCut_grad_bound hQ hCr α w
  have hρ_n : ‖fderiv ℝ (holeCut Q α) w‖ ≤ 3 * C_r * Real.sqrt 2 * Q := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have hv : h = h.re • (1 : ℂ) + h.im • Complex.I := by apply Complex.ext <;> simp
    have hval : fderiv ℝ (holeCut Q α) w h = h.re * dx (holeCut Q α) w + h.im * dy (holeCut Q α) w := by
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      rw [← dx_eq_fderiv ((contDiff_holeCut Q α).differentiable smTop_ne_zero w),
          ← dy_eq_fderiv ((contDiff_holeCut Q α).differentiable smTop_ne_zero w)]
      simp [smul_eq_mul]
    rw [hval, Real.norm_eq_abs]
    have hhn : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hcs : (h.re * dx (holeCut Q α) w + h.im * dy (holeCut Q α) w) ^ 2 ≤
        ‖h‖ ^ 2 * (dx (holeCut Q α) w ^ 2 + dy (holeCut Q α) w ^ 2) := by
      nlinarith only [sq_nonneg (h.re * dy (holeCut Q α) w - h.im * dx (holeCut Q α) w), hhn]
    have hg2 : dx (holeCut Q α) w ^ 2 + dy (holeCut Q α) w ^ 2 ≤ (3 * C_r * Real.sqrt 2 * Q) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hdx, abs_le.mp hdx, hdy, abs_le.mp hdy]
    have hprod_le : (h.re * dx (holeCut Q α) w + h.im * dy (holeCut Q α) w) ^ 2 ≤
        (3 * C_r * Real.sqrt 2 * Q * ‖h‖) ^ 2 :=
      hcs.trans (by rw [mul_pow]; nlinarith only [hg2, sq_nonneg ‖h‖])
    have hB_nn : 0 ≤ 3 * C_r * Real.sqrt 2 * Q * ‖h‖ := by positivity
    nlinarith only [hprod_le, abs_nonneg (h.re * dx (holeCut Q α) w + h.im * dy (holeCut Q α) w),
      sq_abs (h.re * dx (holeCut Q α) w + h.im * dy (holeCut Q α) w), hB_nn]
  have hπ_n := rayProj_deriv_bound hα hne
  have hρ_m := holeCut_mem_Icc Q α w
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hterm : ‖(holeCut Q α w : ℂ) * fderiv ℝ (rayProj α) w h +
      ((fderiv ℝ (holeCut Q α) w h : ℝ) : ℂ) * rayProj α w‖ ≤
      holeCut Q α w * (8 / ‖w - α‖) * ‖h‖ + ‖fderiv ℝ (holeCut Q α) w‖ * ‖h‖ := by
    calc _ ≤ ‖(holeCut Q α w : ℂ) * fderiv ℝ (rayProj α) w h‖ + ‖((fderiv ℝ (holeCut Q α) w h : ℝ) : ℂ) * rayProj α w‖ := norm_add_le _ _
      _ = holeCut Q α w * ‖fderiv ℝ (rayProj α) w h‖ + ‖fderiv ℝ (holeCut Q α) w h‖ * 1 := by
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg hρ_m.1, rayProj_norm_eq_one hα hne,
              Complex.norm_real]
      _ ≤ holeCut Q α w * (8 / ‖w - α‖ * ‖h‖) + ‖fderiv ℝ (holeCut Q α) w‖ * ‖h‖ := add_le_add (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hπ_n (norm_nonneg h))) hρ_m.1)
            (by rw [mul_one]; exact ContinuousLinearMap.le_opNorm _ _)
      _ = _ := by ring
  have hev_eq : ((Complex.ofRealCLM ∘ holeCut Q α) w • fderiv ℝ (rayProj α) w +
      rayProj α w • Complex.ofRealCLM.comp (fderiv ℝ (holeCut Q α) w)) h =
      (holeCut Q α w : ℂ) * fderiv ℝ (rayProj α) w h +
      ((fderiv ℝ (holeCut Q α) w h : ℝ) : ℂ) * rayProj α w := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, mul_comm (rayProj α w)]
  rw [hev_eq]
  by_cases hgt : 1 / Q < ‖w - α‖
  · have hmin : min Q (‖w - α‖)⁻¹ = (‖w - α‖)⁻¹ := min_eq_right <| by
      rw [inv_le_iff_one_le_mul₀ hd_pos]; have := mul_le_mul_of_nonneg_left hgt.le hQ.le; field_simp [hQ.ne'] at this; linarith only [this]
    have hρ0 : ‖fderiv ℝ (holeCut Q α) w‖ = 0 := by
      have hev : holeCut Q α =ᶠ[𝓝 w] fun _ => 1 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds w (sub_pos.mpr hgt)) fun z hz => by
          have hzw : ‖z - w‖ < ‖w - α‖ - 1 / Q := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have ht : ‖w - α‖ ≤ ‖z - α‖ + ‖z - w‖ := by
            calc ‖w - α‖ = ‖(z - α) - (z - w)‖ := by congr 1; ring
              _ ≤ _ := norm_sub_le _ _
          exact holeCut_one_of_ge hQ α z (by linarith only [hzw, ht])
      rw [hev.fderiv_eq, fderiv_const_apply (1 : ℝ), norm_zero]
    rw [hmin]
    calc _ ≤ holeCut Q α w * (8 / ‖w - α‖) * ‖h‖ + ‖fderiv ℝ (holeCut Q α) w‖ * ‖h‖ := hterm
      _ ≤ 1 * (8 * (‖w - α‖)⁻¹) * ‖h‖ + 0 := by
          rw [hρ0, zero_mul]
          refine add_le_add ?_ le_rfl
          rw [show 8 / ‖w - α‖ = 8 * (‖w - α‖)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_m.2 (by positivity)) (norm_nonneg h)
      _ ≤ (3 * C_r * Real.sqrt 2 + 16) * (‖w - α‖)⁻¹ * ‖h‖ := by
          have hnn : 0 ≤ (‖w - α‖)⁻¹ * ‖h‖ := by positivity
          have hc_le : 8 ≤ 3 * C_r * Real.sqrt 2 + 16 := by linarith only [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 3) hCr_nn) (Real.sqrt_nonneg 2)]
          rw [add_zero, one_mul]
          calc 8 * (‖w - α‖)⁻¹ * ‖h‖ = 8 * ((‖w - α‖)⁻¹ * ‖h‖) := by ring
            _ ≤ (3 * C_r * Real.sqrt 2 + 16) * ((‖w - α‖)⁻¹ * ‖h‖) := mul_le_mul_of_nonneg_right hc_le hnn
            _ = (3 * C_r * Real.sqrt 2 + 16) * (‖w - α‖)⁻¹ * ‖h‖ := by ring
  · have hle : ‖w - α‖ ≤ 1 / Q := not_lt.mp hgt
    have hmin : min Q (‖w - α‖)⁻¹ = Q := min_eq_left <| by
      rw [show Q = (1 / Q)⁻¹ by field_simp [hQ.ne']]
      exact inv_anti₀ hd_pos hle
    have hinv_le : 1 / ‖w - α‖ ≤ 2 * Q := by
      rw [div_le_iff₀ hd_pos]
      have := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Q)
      field_simp [hQ.ne'] at this; linarith only [this]
    rw [hmin]
    calc _ ≤ holeCut Q α w * (8 / ‖w - α‖) * ‖h‖ + ‖fderiv ℝ (holeCut Q α) w‖ * ‖h‖ := hterm
      _ ≤ 1 * (16 * Q) * ‖h‖ + (3 * C_r * Real.sqrt 2 * Q) * ‖h‖ := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hρ_m.2 (by rw [show 8 / ‖w - α‖ = 8 * (1 / ‖w - α‖) by ring]; linarith only [hinv_le]) (by positivity) zero_le_one) (norm_nonneg h))
            (mul_le_mul_of_nonneg_right hρ_n (norm_nonneg h))
      _ = (3 * C_r * Real.sqrt 2 + 16) * Q * ‖h‖ := by ring

/-- Expectation bounds over `α ∈ closedBall 0 (1/4)` for `regRet`:
    `∫_{B(0,1/4)} ‖D R_α(w)‖² dα ≤ C_E * log Q` and `∫_{B(0,1/4)} Q² (1 - ‖R_α(w)‖²)² dα ≤ π`! -/
lemma regRet_avg_bounds {Q C_r : ℝ} (hQ : 4 ≤ Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∫ α in Metric.closedBall (0 : ℂ) (1 / 4), ‖fderiv ℝ (regRet Q α) w‖ ^ 2 ≤
      (3 * C_r * Real.sqrt 2 + 16) ^ 2 * (8 * Real.pi * Real.log Q) ∧
    ∫ α in Metric.closedBall (0 : ℂ) (1 / 4), Q ^ 2 * (1 - ‖regRet Q α w‖ ^ 2) ^ 2 ≤ Real.pi := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hCr_nn : 0 ≤ C_r := (abs_nonneg _).trans (hCr 0)
  let K_R := 3 * C_r * Real.sqrt 2 + 16
  constructor
  · have hdom_i : IntegrableOn (fun α : ℂ => K_R ^ 2 * (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹))
        (Metric.closedBall (0 : ℂ) (1 / 4)) := by
      have hm : Measurable (fun α : ℂ => if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) :=
        Measurable.ite (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
          measurable_const ((measurable_const.sub measurable_id).norm.pow_const 2).inv
      refine (integrableOn_const (C := K_R ^ 2 * Q ^ 2) (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1 / 4)).ne).mono'
        (measurable_const.mul hm).aestronglyMeasurable (Filter.Eventually.of_forall fun α => ?_)
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs with h1
      · exact le_rfl
      · have hgt : 1 / Q < ‖w - α‖ := not_le.mp h1
        exact mul_le_mul_of_nonneg_left (by
          rw [inv_le_iff_one_le_mul₀ (pow_pos (lt_trans (by positivity) hgt) 2)]
          have := mul_le_mul_of_nonneg_left hgt.le hQ_pos.le
          field_simp [hQ_pos.ne'] at this; nlinarith only [this]) (sq_nonneg K_R)
    have hpt_d : ∀ α ∈ Metric.closedBall (0 : ℂ) (1 / 4),
        ‖fderiv ℝ (regRet Q α) w‖ ^ 2 ≤ K_R ^ 2 * (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) := fun α hα => by
      have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
      have hb := regRet_deriv_bound hQ_pos hCr hαn (w := w)
      have hmin_sq : (min Q (‖w - α‖)⁻¹) ^ 2 ≤ if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹ := by
        split_ifs with h1
        · exact pow_le_pow_left₀ (by positivity) (min_le_left _ _) 2
        · have := pow_le_pow_left₀ (by positivity) (min_le_right Q (‖w - α‖)⁻¹) 2
          rwa [inv_pow] at this
      calc ‖fderiv ℝ (regRet Q α) w‖ ^ 2
          ≤ (K_R * min Q (‖w - α‖)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = K_R ^ 2 * (min Q (‖w - α‖)⁻¹) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin_sq (sq_nonneg K_R)
    -- Bound integral of `if ‖w - α‖ ≤ 1/Q then Q² else ‖w - α‖⁻²` over `closedBall w 2`!
    let A1 : Set ℂ := Metric.closedBall w (1 / Q)
    let A2 : Set ℂ := {α : ℂ | 1 / Q ≤ ‖α - w‖ ∧ ‖α - w‖ ≤ 2}
    have hsub : Metric.closedBall (0 : ℂ) (1 / 4) ⊆ A1 ∪ A2 := fun α hα => by
      have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
      have hle2 : ‖α - w‖ ≤ 2 := by linarith only [norm_sub_le α w, hαn, hw]
      by_cases h1 : ‖α - w‖ ≤ 1 / Q
      · exact Or.inl (by simpa [A1, Metric.mem_closedBall, dist_eq_norm] using h1)
      · exact Or.inr ⟨(not_le.mp h1).le, hle2⟩
    have hA1_v : ∫ α in A1, Q ^ 2 = Real.pi := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / Q), ENNReal.coe_toReal]
      change (1 / Q) ^ 2 * Real.pi * Q ^ 2 = Real.pi; field_simp [hQ_pos.ne']
    have hA2_v : ∫ α in A2, (‖α - w‖ ^ 2)⁻¹ = 2 * Real.pi * Real.log (2 * Q) := by
      have hab : 1 / Q ≤ 2 := by
        have : 1 / Q ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hQ
        linarith only [this]
      rw [integral_inv_norm_sq_annulus w (by positivity) hab, show (2 : ℝ) / (1 / Q) = 2 * Q by field_simp [hQ_pos.ne']]
    have hlog_le : Real.pi + 2 * Real.pi * Real.log (2 * Q) ≤ 8 * Real.pi * Real.log Q := by
      have h1 : 1 ≤ Real.log Q := by
        rw [Real.le_log_iff_exp_le hQ_pos]
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hQ
      have h2 : Real.log (2 * Q) ≤ 2 * Real.log Q := by
        rw [Real.log_mul (by norm_num) hQ_pos.ne']
        have : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) (by linarith only [hQ])
        linarith only [this]
      nlinarith only [h1, h2, Real.pi_pos]
    have hI_g1 : IntegrableOn (fun α : ℂ => if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) A1 := by
      refine (integrableOn_const (C := Q ^ 2) (measure_closedBall_lt_top (μ := volume) (x := w) (r := 1 / Q)).ne).congr_fun
        (fun α hα => ?_) measurableSet_closedBall
      rw [ite_eq_left (by simpa [A1, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hα)]
    have hI_g2 : IntegrableOn (fun α : ℂ => if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) A2 := by
      have hA2_m : MeasurableSet A2 :=
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
         (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
      have hdom2 : IntegrableOn (fun α : ℂ => Q ^ 2) A2 :=
        integrableOn_const ((measure_mono fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2).trans_lt
          (measure_closedBall_lt_top (μ := volume) (x := w) (r := 2))).ne
      refine hdom2.mono' ((Measurable.ite (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
        measurable_const ((measurable_const.sub measurable_id).norm.pow_const 2).inv).aestronglyMeasurable)
        ((ae_restrict_mem hA2_m).mono fun α hα => by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
          split_ifs with h1
          · exact le_rfl
          · rw [norm_sub_rev]
            rw [inv_le_iff_one_le_mul₀ (pow_pos (lt_of_lt_of_le (by positivity) hα.1) 2)]
            have := mul_le_mul_of_nonneg_left hα.1 hQ_pos.le
            field_simp [hQ_pos.ne'] at this; nlinarith only [this])
    have hU_bd : ∫ α in A1 ∪ A2, (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) ≤
        8 * Real.pi * Real.log Q := by
      have hA2_m : MeasurableSet A2 :=
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
         (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
      have hu : ∫ α in A1 ∪ A2, (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) ≤
          (∫ α in A1, (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹)) +
          (∫ α in A2, (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹)) := by
        let gq : ℂ → ℝ := fun α => if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹
        have hI1' : IntegrableOn gq A1 := hI_g1
        have hI2' : IntegrableOn gq (A2 \ A1) := hI_g2.mono_set Set.sdiff_subset
        have hsu : ∫ α in A1 ∪ (A2 \ A1), gq α = (∫ α in A1, gq α) + ∫ α in A2 \ A1, gq α :=
          setIntegral_union disjoint_sdiff_self_right (hA2_m.diff measurableSet_closedBall) hI1' hI2'
        have hun : A1 ∪ A2 = A1 ∪ (A2 \ A1) := by ext x; simp [or_iff_not_imp_left]
        change ∫ α in A1 ∪ A2, gq α ≤ (∫ α in A1, gq α) + ∫ α in A2, gq α
        rw [hun, hsu]
        have hnn_gq : ∀ α : ℂ, 0 ≤ gq α := fun α => by dsimp only [gq]; split_ifs <;> positivity
        have hmono : ∫ α in A2 \ A1, gq α ≤ ∫ α in A2, gq α :=
          setIntegral_mono_set hI_g2 (Filter.Eventually.of_forall hnn_gq) (Filter.Eventually.of_forall Set.sdiff_subset)
        linarith only [hsu, hun ▸ le_refl (∫ α in A1 ∪ A2, gq α), hmono]
      have he1 : ∫ α in A1, (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) = Real.pi := by
        rw [setIntegral_congr_fun measurableSet_closedBall fun α hα =>
          ite_eq_left (by simpa [A1, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hα), hA1_v]
      have he2 : ∫ α in A2, (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) ≤ 2 * Real.pi * Real.log (2 * Q) := by
        have hI_inv : IntegrableOn (fun α : ℂ => (‖α - w‖ ^ 2)⁻¹) A2 :=
          (continuousOn_inv₀.comp ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
            fun α (hα : α ∈ A2) => pow_ne_zero 2 (lt_of_lt_of_le (by positivity) hα.1).ne').integrableOn_compact
            ((isCompact_closedBall w 2).of_isClosed_subset
              ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
               (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
              fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2)
        have hle := setIntegral_mono_on hI_g2 hI_inv
          (((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
            (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet)
          fun α hα => by
            split_ifs with h1
            · rw [norm_sub_rev] at h1
              have heq : ‖α - w‖ = 1 / Q := le_antisymm h1 hα.1
              rw [heq]; field_simp [hQ_pos.ne']; exact le_rfl
            · rw [norm_sub_rev]
        rw [hA2_v] at hle; exact hle
      linarith only [hu, he1, he2, hlog_le]
    have hcont_f : ContinuousOn (fun α : ℂ => ‖fderiv ℝ (regRet Q α) w‖ ^ 2) (Metric.closedBall (0 : ℂ) (1 / 4)) := by
      have hfd_cont : ∀ α ∈ Metric.closedBall (0 : ℂ) (1 / 4),
          ContinuousAt (fun α' : ℂ => fderiv ℝ (regRet Q α') w) α := fun α hα => by
        have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
        by_cases h1 : ‖w - α‖ < 1 / (2 * Q)
        · have hev : (fun α' : ℂ => fderiv ℝ (regRet Q α') w) =ᶠ[𝓝 α] fun _ => 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds α (sub_pos.mpr h1)) fun α' hα' => by
              have hd' : ‖α' - α‖ < 1 / (2 * Q) - ‖w - α‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hα'
              have hlt : ‖w - α'‖ < 1 / (2 * Q) := by
                have ht : ‖w - α'‖ ≤ ‖w - α‖ + ‖α' - α‖ := by
                  calc ‖w - α'‖ = ‖(w - α) - (α' - α)‖ := by congr 1; ring
                    _ ≤ _ := norm_sub_le _ _
                linarith only [hd', ht]
              have hz : regRet Q α' =ᶠ[𝓝 w] fun _ => 0 :=
                Filter.eventually_of_mem (Metric.ball_mem_nhds w (sub_pos.mpr hlt)) fun z hz => by
                  have hzw : ‖z - w‖ < 1 / (2 * Q) - ‖w - α'‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
                  have ht : ‖z - α'‖ ≤ ‖w - α'‖ + ‖z - w‖ := by
                    calc ‖z - α'‖ = ‖(w - α') + (z - w)‖ := by congr 1; ring
                      _ ≤ _ := norm_add_le _ _
                  simp [regRet, holeCut_zero_of_le hQ_pos α' z (by linarith only [hzw, ht])]
              dsimp only; rw [hz.fderiv_eq, fderiv_const_apply (0 : ℂ)]
          exact continuousAt_const.congr hev.symm
        · have hne : w ≠ α := fun h => by rw [h, sub_self, norm_zero] at h1; exact h1 (by positivity)
          let G : ℂ × ℂ → ℂ := fun p => regRet Q p.1 p.2
          have hv_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => p.2 - p.1) := contDiff_snd.sub contDiff_fst
          have hc_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => p.1.re * (p.2 - p.1).re + p.1.im * (p.2 - p.1).im) :=
            ((Complex.reCLM.contDiff.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp hv_cd)).add
            ((Complex.imCLM.contDiff.comp contDiff_fst).mul (Complex.imCLM.contDiff.comp hv_cd))
          have hvn_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => ‖p.2 - p.1‖ ^ 2) := by
            have heq : (fun p : ℂ × ℂ => ‖p.2 - p.1‖ ^ 2) = fun p => (p.2 - p.1).re ^ 2 + (p.2 - p.1).im ^ 2 :=
              funext fun p => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            rw [heq]
            exact ((Complex.reCLM.contDiff.comp hv_cd).pow 2).add ((Complex.imCLM.contDiff.comp hv_cd).pow 2)
          have hhc_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => holeCut Q p.1 p.2) := by
            have heq : (fun p : ℂ × ℂ => holeCut Q p.1 p.2) = fun p => ramp ((4 * Q ^ 2 * ‖p.2 - p.1‖ ^ 2 - 1) / 3) := rfl
            rw [heq]; exact contDiff_ramp.comp (((contDiff_const.mul hvn_cd).sub contDiff_const).div_const 3)
          have hs_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ =>
              (p.1.re * (p.2 - p.1).re + p.1.im * (p.2 - p.1).im) ^ 2 + (1 - ‖p.1‖ ^ 2) * ‖p.2 - p.1‖ ^ 2) := by
            have han_cd : ContDiff ℝ smTop (fun p : ℂ × ℂ => ‖p.1‖ ^ 2) := by
              have heq : (fun p : ℂ × ℂ => ‖p.1‖ ^ 2) = fun p => p.1.re ^ 2 + p.1.im ^ 2 :=
                funext fun p => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              rw [heq]; exact ((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)
            exact (hc_cd.pow 2).add ((contDiff_const.sub han_cd).mul hvn_cd)
          have hs_pos : 0 < (α.re * (w - α).re + α.im * (w - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖w - α‖ ^ 2 :=
            lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2))
              (ray_disc_pos hαn hne)
          have hsqrt_cd : ContDiffAt ℝ smTop Real.sqrt
              ((α.re * (w - α).re + α.im * (w - α).im) ^ 2 + (1 - ‖α‖ ^ 2) * ‖w - α‖ ^ 2) := by
            change ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt _
            exact contDiffAt_infty.mpr fun _ => Real.contDiffAt_sqrt hs_pos.ne'
          have hrt_cd : ContDiffAt ℝ smTop (fun p : ℂ × ℂ => rayT p.1 p.2) (α, w) :=
            (hc_cd.neg.contDiffAt.add (hsqrt_cd.comp (α, w) hs_cd.contDiffAt)).div hvn_cd.contDiffAt
              (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
          have hG_cd : ContDiffAt ℝ smTop G (α, w) :=
            (Complex.ofRealCLM.contDiff.contDiffAt.comp (α, w) hhc_cd.contDiffAt).mul
              (contDiff_fst.contDiffAt.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp (α, w) hrt_cd).mul hv_cd.contDiffAt))
          have hG_c1 : ContDiffAt ℝ 1 G (α, w) := hG_cd.of_le (by
            change (1 : WithTop ℕ∞) ≤ WithTop.some (⊤ : WithTop ℕ)
            exact WithTop.coe_le_coe.mpr le_top)
          have hfd_G : ContinuousAt (fderiv ℝ G) (α, w) :=
            hG_c1.continuousAt_fderiv one_ne_zero
          have hev_eq : (fun α' : ℂ => fderiv ℝ (regRet Q α') w) =ᶠ[𝓝 α]
              fun α' => (fderiv ℝ G (α', w)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ) := by
            have hnb : ∀ᶠ p in 𝓝 (α, w), ContDiffAt ℝ 1 G p := hG_c1.eventually (by simp)
            have hnb' : ∀ᶠ α' in 𝓝 α, DifferentiableAt ℝ G (α', w) :=
              ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hnb).mono fun α' hα' =>
                hα'.differentiableAt one_ne_zero
            exact hnb'.mono fun α' hα' =>
              (hα'.hasFDerivAt.comp w ((hasFDerivAt_const α' w).prodMk (hasFDerivAt_id w))).fderiv
          have hlin : ContinuousAt (fun α' : ℂ => (fderiv ℝ G (α', w)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) α :=
            (ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip (ContinuousLinearMap.inr ℝ ℂ ℂ) |>.continuous.continuousAt.comp
              (ContinuousAt.comp (g := fderiv ℝ G) (f := fun α' : ℂ => (α', w)) hfd_G
                (continuous_id.prodMk continuous_const).continuousAt)
          exact hlin.congr hev_eq.symm
      exact fun α hα => ((hfd_cont α hα).norm.pow 2).continuousWithinAt
    have hfm : AEStronglyMeasurable (fun α : ℂ => ‖fderiv ℝ (regRet Q α) w‖ ^ 2)
        (volume.restrict (Metric.closedBall (0 : ℂ) (1 / 4))) :=
      (hcont_f.aestronglyMeasurable measurableSet_closedBall)
    calc ∫ α in Metric.closedBall (0 : ℂ) (1 / 4), ‖fderiv ℝ (regRet Q α) w‖ ^ 2
        ≤ ∫ α in Metric.closedBall (0 : ℂ) (1 / 4),
            K_R ^ 2 * (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) :=
          setIntegral_mono_on (hdom_i.mono' hfm ((ae_restrict_mem measurableSet_closedBall).mono fun α hα => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_d α hα))
            hdom_i measurableSet_closedBall hpt_d
      _ = K_R ^ 2 * ∫ α in Metric.closedBall (0 : ℂ) (1 / 4),
            (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) := integral_const_mul _ _
      _ ≤ K_R ^ 2 * ∫ α in A1 ∪ A2,
            (if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hI_g1.union hI_g2)
              (Filter.Eventually.of_forall fun α => by change 0 ≤ if ‖w - α‖ ≤ 1 / Q then Q ^ 2 else (‖w - α‖ ^ 2)⁻¹; split_ifs <;> positivity)
              (Filter.Eventually.of_forall hsub)) (sq_nonneg K_R)
      _ ≤ K_R ^ 2 * (8 * Real.pi * Real.log Q) := mul_le_mul_of_nonneg_left hU_bd (sq_nonneg K_R)
  · have hdom_i : IntegrableOn (fun α : ℂ => (Metric.closedBall w (1 / Q)).indicator (fun _ => Q ^ 2) α)
        (Metric.closedBall (0 : ℂ) (1 / 4)) :=
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := w) (r := 1 / Q)).ne)).integrableOn
    have hpt_p : ∀ α ∈ Metric.closedBall (0 : ℂ) (1 / 4),
        Q ^ 2 * (1 - ‖regRet Q α w‖ ^ 2) ^ 2 ≤
          (Metric.closedBall w (1 / Q)).indicator (fun _ => Q ^ 2) α := fun α hα => by
      have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
      by_cases hm : α ∈ Metric.closedBall w (1 / Q)
      · rw [Set.indicator_of_mem hm]
        have hn := regRet_norm_le_one (Q := Q) hαn w
        have h1 : 0 ≤ 1 - ‖regRet Q α w‖ ^ 2 := by nlinarith only [hn, norm_nonneg (regRet Q α w)]
        have h2 : 1 - ‖regRet Q α w‖ ^ 2 ≤ 1 := by linarith only [sq_nonneg ‖regRet Q α w‖]
        have hsq : (1 - ‖regRet Q α w‖ ^ 2) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
        nlinarith only [hsq, sq_nonneg Q]
      · rw [Set.indicator_of_notMem hm]
        have hgt : 1 / Q < ‖w - α‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hm)
        have hne : w ≠ α := fun h => by rw [h, sub_self, norm_zero] at hgt; linarith only [hgt, show (0 : ℝ) < 1 / Q by positivity]
        dsimp [regRet]
        rw [holeCut_one_of_ge hQ_pos α w hgt.le, Complex.ofReal_one, one_mul, rayProj_norm_eq_one hαn hne]
        simp
    have hmeas_p : AEStronglyMeasurable (fun α : ℂ => Q ^ 2 * (1 - ‖regRet Q α w‖ ^ 2) ^ 2)
        (volume.restrict (Metric.closedBall (0 : ℂ) (1 / 4))) := by
      have hcont : ContinuousOn (fun α : ℂ => Q ^ 2 * (1 - ‖regRet Q α w‖ ^ 2) ^ 2)
          (Metric.closedBall (0 : ℂ) (1 / 4)) := fun α hα => by
        have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
        have hrc : ContinuousAt (fun α' : ℂ => regRet Q α' w) α := by
          by_cases h1 : ‖w - α‖ < 1 / (2 * Q)
          · have hev : (fun α' => regRet Q α' w) =ᶠ[𝓝 α] fun _ => 0 :=
              Filter.eventually_of_mem (Metric.ball_mem_nhds α (sub_pos.mpr h1)) fun α' hα' => by
                have hd' : ‖α' - α‖ < 1 / (2 * Q) - ‖w - α‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hα'
                have ht : ‖w - α'‖ ≤ ‖w - α‖ + ‖α' - α‖ := by
                  calc ‖w - α'‖ = ‖(w - α) - (α' - α)‖ := by congr 1; ring
                    _ ≤ _ := norm_sub_le _ _
                simp [regRet, holeCut_zero_of_le hQ_pos α' w (by linarith only [hd', ht])]
            exact continuousAt_const.congr hev.symm
          · have hne : w ≠ α := fun h => by rw [h, sub_self, norm_zero] at h1; exact h1 (by positivity)
            have hhc : ContinuousAt (fun α' : ℂ => holeCut Q α' w) α := by
              dsimp only [holeCut]
              exact contDiff_ramp.continuous.continuousAt.comp (by fun_prop)
            have hv : ContinuousAt (fun α' : ℂ => w - α') α := by fun_prop
            have hc : ContinuousAt (fun α' : ℂ => α'.re * (w - α').re + α'.im * (w - α').im) α := by fun_prop
            have hvn : ContinuousAt (fun α' : ℂ => ‖w - α'‖ ^ 2) α := by fun_prop
            have hrt : ContinuousAt (fun α' : ℂ => rayT α' w) α :=
              (hc.neg.add (Real.continuous_sqrt.continuousAt.comp ((hc.pow 2).add ((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).mul hvn)))).div
                hvn (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
            exact (Complex.continuous_ofReal.continuousAt.comp hhc).mul
              (continuousAt_id.add ((Complex.continuous_ofReal.continuousAt.comp hrt).mul hv))
        exact (continuousAt_const.mul ((continuousAt_const.sub (hrc.norm.pow 2)).pow 2)).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_closedBall
    calc ∫ α in Metric.closedBall (0 : ℂ) (1 / 4), Q ^ 2 * (1 - ‖regRet Q α w‖ ^ 2) ^ 2
        ≤ ∫ α in Metric.closedBall (0 : ℂ) (1 / 4), (Metric.closedBall w (1 / Q)).indicator (fun _ => Q ^ 2) α :=
          setIntegral_mono_on (hdom_i.mono' hmeas_p ((ae_restrict_mem measurableSet_closedBall).mono fun α hα => by
            rw [Real.norm_of_nonneg (by positivity)]; exact hpt_p α hα))
            hdom_i measurableSet_closedBall hpt_p
      _ ≤ ∫ α : ℂ, (Metric.closedBall w (1 / Q)).indicator (fun _ => Q ^ 2) α :=
          setIntegral_le_integral ((integrable_indicator_iff measurableSet_closedBall).mpr
            (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := w) (r := 1 / Q)).ne))
            (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
      _ = Real.pi := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real,
              Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
              ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / Q), ENNReal.coe_toReal]
          change (1 / Q) ^ 2 * Real.pi * Q ^ 2 = Real.pi; field_simp [hQ_pos.ne']

end GeoMovingDisc
