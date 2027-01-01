import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangePDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangeStrong
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreen
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenPDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.GreenLowerBound
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.GradientBound

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Real area of a complex ball of radius r ≥ 0 equals π * r^2. -/
lemma volume_real_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball z r) = Real.pi * r ^ 2 := by
  have h := lintegral_ball_radial z hr (g := fun _ => (1 : ENNReal)) measurable_const
  simp only [mul_one, setLIntegral_one] at h
  have hrint : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal t = ENNReal.ofReal (r ^ 2 / 2) := by
    have hi : IntegrableOn (fun t : ℝ => t) (Ioo (0 : ℝ) r) volume :=
      (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht => ht.1.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 2 / 2)
          (f' := fun t : ℝ => t)
          (fun t _ => ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
          (continuous_id.intervalIntegrable _ _)]
    congr 1; ring
  rw [hrint, ← ENNReal.ofReal_mul (by positivity),
      show 2 * Real.pi * (r ^ 2 / 2) = Real.pi * r ^ 2 by ring] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by positivity)]

/-- Any ball centered in closure unitDisk of radius r ∈ (0, 1] contains a sub-ball of radius r/2
    lying inside unitDisk ∩ ball w₀ r. -/
lemma exists_subball_unitDisk {w₀ : ℂ} (hw₀ : w₀ ∈ closure unitDisk) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ c : ℂ, ball c (r / 2) ⊆ unitDisk ∩ ball w₀ r := by
  have hw0n : ‖w₀‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hw₀
  by_cases hle : ‖w₀‖ ≤ 1 - r / 2
  · refine ⟨w₀, fun w hw => ⟨?_, ball_subset_ball (by linarith) hw⟩⟩
    rw [unitDisk, mem_ball_zero_iff]
    have hd : ‖w - w₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hw
    calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by ring_nf
      _ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_add_le _ _
      _ < 1 := by linarith
  · push Not at hle
    have hwn_pos : 0 < ‖w₀‖ := by linarith
    set c : ℂ := ((1 - r / 2) / ‖w₀‖ : ℝ) • w₀
    have hc_norm : ‖c‖ = 1 - r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hwn_pos.le),
          div_mul_cancel₀ _ hwn_pos.ne']
    have hc_dist : ‖c - w₀‖ ≤ r / 2 := by
      rw [show c - w₀ = ((1 - r / 2) / ‖w₀‖ - 1 : ℝ) • w₀ by unfold c; rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs,
          show (1 - r / 2) / ‖w₀‖ - 1 = -((‖w₀‖ - (1 - r / 2)) / ‖w₀‖) by field_simp [hwn_pos.ne']; ring,
          abs_neg, abs_of_nonneg (div_nonneg (by linarith) hwn_pos.le),
          div_mul_cancel₀ _ hwn_pos.ne']
      linarith
    refine ⟨c, fun w hw => ⟨?_, ?_⟩⟩
    · rw [unitDisk, mem_ball_zero_iff]
      have hd : ‖w - c‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖c + (w - c)‖ := by ring_nf
        _ ≤ ‖c‖ + ‖w - c‖ := norm_add_le _ _
        _ < 1 := by linarith
    · rw [mem_ball, dist_eq_norm]
      have hd : ‖w - c‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hw
      calc ‖w - w₀‖ = ‖(w - c) + (c - w₀)‖ := by ring_nf
        _ ≤ ‖w - c‖ + ‖c - w₀‖ := norm_add_le _ _
        _ < r := by linarith

/-- Continuity of the Kelvin reflection extension on closedBall 0 3. -/
lemma kelvin_ext_continuousOn {h : ℂ → ℝ} (hh : ContinuousOn h (closure unitDisk)) :
    ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then h w else h (kelvin w)) (closedBall (0 : ℂ) 3) := by
  have h_in : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then h w else h (kelvin w)) (closedBall (0 : ℂ) 1) :=
    (hh.mono (by rw [unitDisk_closure])).congr fun w hw => by
      simp [show ‖w‖ ≤ 1 by simpa [mem_closedBall_zero_iff] using hw]
  have h_out : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then h w else h (kelvin w))
      (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) := by
    have hk_c : ContinuousOn kelvin (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) := fun w hw =>
      (kelvin_contDiffAt (fun h0 => by
        have : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
        rw [h0, norm_zero] at this; linarith)).continuousAt.continuousWithinAt
    have hk_maps : MapsTo kelvin (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) (closure unitDisk) :=
      fun w hw => by
        rw [unitDisk_closure, mem_closedBall_zero_iff, kelvin_norm]
        exact inv_le_one_of_one_le₀ (by simpa [mem_ball_zero_iff, not_lt] using hw.2)
    exact (hh.comp hk_c hk_maps).congr fun w hw => by
      have hw1 : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
      split_ifs with hle
      · dsimp only [Function.comp_apply]; rw [kelvin_eq_self (le_antisymm hle hw1)]
      · rfl
  have hunion : closedBall (0 : ℂ) 3 = closedBall (0 : ℂ) 1 ∪ (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) := by
    ext w; simp only [mem_union, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨fun hw => by by_cases h1 : ‖w‖ ≤ 1; exact Or.inl h1; exact Or.inr ⟨hw, by linarith⟩,
      fun h => h.elim (fun h1 => by linarith) (fun h2 => h2.1)⟩
  rw [hunion]
  exact h_in.union_of_isClosed h_out isClosed_closedBall (isClosed_closedBall.sdiff isOpen_ball)

/-- Difference of log norms along a short segment avoiding w. -/
private lemma abs_log_norm_sub_le {w z₀ e : ℂ} {t : ℝ} (he : ‖e‖ = 1)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, w ≠ z₀ + ((s * t : ℝ) : ℂ) * e) :
    |Real.log ‖w - (z₀ + (t : ℂ) * e)‖ - Real.log ‖w - z₀‖| ≤
      |t| * ∫ s in (0 : ℝ)..1, ‖w - (z₀ + ((s * t : ℝ) : ℂ) * e)‖⁻¹ := by
  set ξ : ℝ → ℂ := fun s => z₀ + ((s * t : ℝ) : ℂ) * e
  set f : ℝ → ℝ := fun s => Real.log ‖w - ξ s‖
  set f' : ℝ → ℝ := fun s =>
    -(((w - ξ s).re * (t * e.re) + (w - ξ s).im * (t * e.im)) / ‖w - ξ s‖ ^ 2)
  have hhd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s hs => by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hp : 0 < ‖w - ξ s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hoff s hs)))
    have hre_d : HasDerivAt (fun r : ℝ => (w - ξ r).re) (-(t * e.re)) s := by
      have : (fun r : ℝ => (w - ξ r).re) = fun r => (w.re - z₀.re) - r * (t * e.re) := by
        funext r; simp [ξ, Complex.mul_re]; ring
      rw [this]
      exact ((hasDerivAt_const s _).sub ((hasDerivAt_id s).mul_const (t * e.re))).congr_deriv (by ring)
    have him_d : HasDerivAt (fun r : ℝ => (w - ξ r).im) (-(t * e.im)) s := by
      have : (fun r : ℝ => (w - ξ r).im) = fun r => (w.im - z₀.im) - r * (t * e.im) := by
        funext r; simp [ξ, Complex.mul_im]; ring
      rw [this]
      exact ((hasDerivAt_const s _).sub ((hasDerivAt_id s).mul_const (t * e.im))).congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun r : ℝ => ‖w - ξ r‖ ^ 2)
        (-2 * ((w - ξ s).re * (t * e.re) + (w - ξ s).im * (t * e.im))) s := by
      rw [show (fun r : ℝ => ‖w - ξ r‖ ^ 2) = fun r => (w - ξ r).re ^ 2 + (w - ξ r).im ^ 2 from
        funext fun r => norm_sq_eq_re_im _]
      exact ((hre_d.pow 2).add (him_d.pow 2)).congr_deriv (by ring)
    have heq : f = fun r => (1 / 2 : ℝ) * Real.log (‖w - ξ r‖ ^ 2) :=
      funext fun r => by dsimp only [f]; rw [Real.log_pow]; ring
    rw [heq]
    exact ((hsq_d.log hp.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp only [f']; field_simp [hp.ne'])
  have hξ_c : Continuous ξ :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hf'_c : ContinuousOn f' (Icc 0 1) := fun s hs => by
    have hp : ‖w - ξ s‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hoff s hs)))).ne'
    have huc : Continuous (fun r => w - ξ r) := continuous_const.sub hξ_c
    exact (((((Complex.continuous_re.comp huc).mul continuous_const).add
      ((Complex.continuous_im.comp huc).mul continuous_const)).continuousAt.div
      (huc.norm.pow 2).continuousAt hp).neg).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hf'_c.intervalIntegrable_of_Icc (by norm_num))
  have hval : Real.log ‖w - (z₀ + (t : ℂ) * e)‖ - Real.log ‖w - z₀‖ = ∫ s in (0 : ℝ)..1, f' s := by
    simpa [f, ξ] using hftc.symm
  have hinv_c : ContinuousOn (fun s : ℝ => ‖w - ξ s‖⁻¹) (Icc 0 1) := fun s hs =>
    ((continuous_const.sub hξ_c).norm.continuousAt.inv₀
      (norm_pos_iff.2 (sub_ne_zero.2 (hoff s hs))).ne').continuousWithinAt
  rw [hval, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm (f := f') (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
  refine intervalIntegral.integral_mono_on (by norm_num)
    (hf'_c.norm.intervalIntegrable_of_Icc (by norm_num))
    ((continuousOn_const.mul hinv_c).intervalIntegrable_of_Icc (by norm_num)) fun s hs => ?_
  have hne : 0 < ‖w - ξ s‖ := norm_pos_iff.2 (sub_ne_zero.2 (hoff s hs))
  have hcs : |(w - ξ s).re * e.re + (w - ξ s).im * e.im| ≤ ‖w - ξ s‖ := by
    have h1 : ((w - ξ s).re * e.re + (w - ξ s).im * e.im) ^ 2 ≤ ‖w - ξ s‖ ^ 2 * ‖e‖ ^ 2 := by
      rw [norm_sq_eq_re_im, norm_sq_eq_re_im]
      nlinarith [sq_nonneg ((w - ξ s).re * e.im - (w - ξ s).im * e.re)]
    rw [he, one_pow, mul_one] at h1
    nlinarith [sq_abs ((w - ξ s).re * e.re + (w - ξ s).im * e.im),
      abs_nonneg ((w - ξ s).re * e.re + (w - ξ s).im * e.im)]
  rw [Real.norm_eq_abs]; dsimp only [f']
  rw [abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hne),
      show (w - ξ s).re * (t * e.re) + (w - ξ s).im * (t * e.im) =
          t * ((w - ξ s).re * e.re + (w - ξ s).im * e.im) by ring, abs_mul]
  calc |t| * |(w - ξ s).re * e.re + (w - ξ s).im * e.im| / ‖w - ξ s‖ ^ 2
      ≤ |t| * ‖w - ξ s‖ / ‖w - ξ s‖ ^ 2 := by gcongr
    _ = |t| * ‖w - ξ s‖⁻¹ := by field_simp [hne.ne']

/-- Almost every w ∈ ℂ avoids the line {z₀ + r * e : r ∈ ℝ}. -/
private lemma ae_not_on_line (z₀ e : ℂ) (he : ‖e‖ = 1) :
    ∀ᵐ w : ℂ ∂volume, ∀ r : ℝ, w ≠ z₀ + (r : ℂ) * e := by
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
  have hS_null : volume {w : ℂ | ((w - z₀) / e).im = 0} = 0 := by
    have h1 : volume {u : ℂ | u.im = 0} = 0 := by
      have hvp := Complex.volume_preserving_equiv_real_prod.symm
      have hpre : Complex.measurableEquivRealProd.symm ⁻¹' {u : ℂ | u.im = 0} = univ ×ˢ {(0 : ℝ)} := by
        ext p; simp [Complex.measurableEquivRealProd]
      rw [← hvp.measure_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding, hpre,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hscale : volume ((fun u : ℂ => e * u) '' {u : ℂ | u.im = 0}) = 0 := by
      rw [show ((fun u : ℂ => e * u) '' {u : ℂ | u.im = 0}) = (LinearMap.mulLeft ℝ e) '' {u : ℂ | u.im = 0} from rfl,
          Measure.addHaar_image_linearMap, h1, mul_zero]
    have hsub : {w : ℂ | ((w - z₀) / e).im = 0} ⊆
        (fun v : ℂ => z₀ + v) '' ((fun u : ℂ => e * u) '' {u : ℂ | u.im = 0}) := by
      intro w hw; refine ⟨w - z₀, ⟨(w - z₀) / e, hw, by field_simp [he0]⟩, by ring⟩
    exact measure_mono_null hsub (by
      have heq_img : (fun v : ℂ => z₀ + v) '' ((fun u : ℂ => e * u) '' {u : ℂ | u.im = 0}) =
          (fun v : ℂ => -z₀ + v) ⁻¹' ((fun u : ℂ => e * u) '' {u : ℂ | u.im = 0}) := by
        ext w; constructor
        · rintro ⟨v, hv, rfl⟩; simpa using hv
        · intro hw; exact ⟨-z₀ + w, hw, by ring⟩
      rw [heq_img, measure_preimage_add, hscale])
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) hS_null
  push Not at hw; obtain ⟨r, hr⟩ := hw
  show ((w - z₀) / e).im = 0
  rw [hr, show (z₀ + (r : ℂ) * e - z₀) / e = (r : ℂ) by field_simp [he0]; ring, Complex.ofReal_im]

/-- Bound on the volume term I1 in the gradient estimate. -/
private lemma grad_I1_bound {z e : ℂ} {ρ t M_L : ℝ} {lapStar : ℂ → ℝ}
    (hρ0 : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (ht0 : 0 < t) (htρ : t ≤ ρ / 4) (he : ‖e‖ = 1)
    (hML0 : 0 ≤ M_L) (hLS_c : ContinuousOn lapStar (closedBall z (2 * ρ)))
    (hLS_bd : ∀ w : ℂ, |lapStar w| ≤ M_L) :
    let ζ := z + (t : ℂ) * e
    let η := bumpC2 z ρ
    |(∫ w in ball z (2 * ρ), Real.log (2 * ρ / ‖w - ζ‖) * (-(η w * lapStar w))) -
     (∫ w in ball z (2 * ρ), Real.log (2 * ρ / ‖w - z‖) * (-(η w * lapStar w)))| ≤
      2 * Real.pi * t * (3 * ρ * M_L) := by
  intro ζ η
  have hfin : IsFiniteMeasure (volume.restrict (ball z (2 * ρ))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono ball_subset_closedBall)
          (isCompact_closedBall z (2 * ρ)).measure_lt_top⟩
  have hlog_int : ∀ ξ : ℂ, ‖ξ - z‖ ≤ ρ / 2 →
      IntegrableOn (fun w => Real.log (2 * ρ / ‖w - ξ‖) * (-(η w * lapStar w)))
        (ball z (2 * ρ)) volume := fun ξ hξ => by
    have hsub : ball z (2 * ρ) ⊆ ball ξ (3 * ρ) := fun w hw => by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖w - z‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw
      calc ‖w - ξ‖ = ‖(w - z) - (ξ - z)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖ξ - z‖ := norm_sub_le _ _
        _ < 3 * ρ := by linarith
    have hdom : IntegrableOn (fun w => (|Real.log (2 * ρ)| + 2 * ‖w - ξ‖⁻¹) * M_L)
        (ball z (2 * ρ)) volume :=
      ((integrable_const _).add
        (((integral_inv_norm_ball ξ (by linarith : 0 ≤ 3 * ρ)).1.mono_set hsub).const_mul 2)).mul_const M_L
    have hne : ∀ᵐ w ∂(volume.restrict (ball z (2 * ρ))), w ≠ ξ := by
      refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
    have hLm : AEStronglyMeasurable lapStar (volume.restrict (ball z (2 * ρ))) :=
      (hLS_c.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
    have hm : AEStronglyMeasurable (fun w => Real.log (2 * ρ / ‖w - ξ‖) * (-(η w * lapStar w)))
        (volume.restrict (ball z (2 * ρ))) :=
      (Real.measurable_log.comp (measurable_const.div (continuous_id.sub continuous_const).norm.measurable)).aestronglyMeasurable.mul
        (((bumpC2_contDiff z ρ).continuous.aestronglyMeasurable.mul hLm).neg)
    refine hdom.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, hne] with w hw hne'
    have hwp : 0 < ‖w - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
    have hw1 : ‖w - ξ‖ ≤ 1 := by
      have h1 : ‖w - z‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw
      have : ‖w - ξ‖ ≤ ‖w - z‖ + ‖ξ - z‖ := by
        calc ‖w - ξ‖ = ‖(w - z) - (ξ - z)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (bumpC2_mem_Icc z ρ w).1]
    have hlr : |Real.log (2 * ρ / ‖w - ξ‖)| ≤ |Real.log (2 * ρ)| + 2 * ‖w - ξ‖⁻¹ := by
      rw [Real.log_div (by positivity) hwp.ne']
      exact (abs_sub _ _).trans (add_le_add_right (abs_log_le_two_inv hwp hw1) _)
    have hη_nn : 0 ≤ η w := (bumpC2_mem_Icc z ρ w).1
    have hη_le : η w ≤ 1 := (bumpC2_mem_Icc z ρ w).2
    exact mul_le_mul hlr
      ((mul_le_mul hη_le (hLS_bd w) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      (by positivity) (by positivity)
  have hζ_d : ‖ζ - z‖ ≤ ρ / 2 := by
    rw [show ζ - z = (t : ℂ) * e by ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, he, mul_one]; linarith
  have hi1 := hlog_int ζ hζ_d
  have hi2 := hlog_int z (by simp; linarith)
  rw [← integral_sub hi1 hi2]
  have hae_off : ∀ᵐ w ∂(volume.restrict (ball z (2 * ρ))),
      ∀ s ∈ Icc (0 : ℝ) 1, w ≠ z + ((s * t : ℝ) : ℂ) * e :=
    ae_restrict_of_ae ((ae_not_on_line z e he).mono fun w hw s _ => hw (s * t))
  set ξ : ℝ → ℂ := fun s => z + ((s * t : ℝ) : ℂ) * e
  have hmeas_p : Measurable (fun p : ℂ × ℝ => ENNReal.ofReal ‖p.1 - ξ p.2‖⁻¹) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_fst.sub (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)).mul continuous_const))).norm.measurable.inv)
  have htonelli : ∫⁻ w in ball z (2 * ρ), (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖w - ξ s‖⁻¹) ≤
      ENNReal.ofReal (6 * Real.pi * ρ) := by
    rw [lintegral_lintegral_swap hmeas_p.aemeasurable]
    have hinner : ∀ s ∈ Ioo (0 : ℝ) 1,
        ∫⁻ w in ball z (2 * ρ), ENNReal.ofReal ‖w - ξ s‖⁻¹ ≤ ENNReal.ofReal (6 * Real.pi * ρ) :=
      fun s hs => by
        have hsub : ball z (2 * ρ) ⊆ ball (ξ s) (3 * ρ) := fun w hw => by
          rw [mem_ball, dist_eq_norm]
          have h1 : ‖w - z‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw
          have h2 : ‖ξ s - z‖ ≤ ρ := by
            rw [show ξ s - z = ((s * t : ℝ) : ℂ) * e by ring, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg hs.1.le ht0.le), he, mul_one]
            nlinarith [hs.2]
          calc ‖w - ξ s‖ = ‖(w - z) - (ξ s - z)‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖ξ s - z‖ := norm_sub_le _ _
            _ < 3 * ρ := by linarith
        exact (lintegral_mono_set hsub).trans (by
          rw [lintegral_inv_norm_ball (ξ s) (by linarith : 0 ≤ 3 * ρ)]
          exact ENNReal.ofReal_le_ofReal (by linarith))
    calc ∫⁻ s in Ioo (0 : ℝ) 1, (∫⁻ w in ball z (2 * ρ), ENNReal.ofReal ‖w - ξ s‖⁻¹)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (6 * Real.pi * ρ) :=
            setLIntegral_mono_ae aemeasurable_const (ae_of_all _ hinner)
      _ = ENNReal.ofReal (6 * Real.pi * ρ) := by
            rw [setLIntegral_const, Real.volume_Ioo]; norm_num
  have hpt : ∀ᵐ w ∂(volume.restrict (ball z (2 * ρ))),
      ENNReal.ofReal |(Real.log (2 * ρ / ‖w - ζ‖) * (-(η w * lapStar w)) -
        Real.log (2 * ρ / ‖w - z‖) * (-(η w * lapStar w)))| ≤
      ENNReal.ofReal (M_L * t) * ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖w - ξ s‖⁻¹ := by
    filter_upwards [hae_off] with w hoff
    have hlog_diff : Real.log (2 * ρ / ‖w - ζ‖) - Real.log (2 * ρ / ‖w - z‖) =
        -(Real.log ‖w - ζ‖ - Real.log ‖w - z‖) := by
      have h1 : 0 < ‖w - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 (by simpa [ξ, ζ] using hoff 1 ⟨by norm_num, le_refl _⟩))
      have h2 : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (by simpa [ξ] using hoff 0 ⟨le_refl _, by norm_num⟩))
      rw [Real.log_div (by positivity) h1.ne', Real.log_div (by positivity) h2.ne']; ring
    have hbd_w : |Real.log (2 * ρ / ‖w - ζ‖) - Real.log (2 * ρ / ‖w - z‖)| ≤
        t * ∫ s in (0 : ℝ)..1, ‖w - ξ s‖⁻¹ := by
      rw [hlog_diff, abs_neg]
      dsimp only [ζ, ξ]
      simpa [abs_of_pos ht0] using abs_log_norm_sub_le he hoff
    have hηL : |-(η w * lapStar w)| ≤ M_L := by
      rw [abs_neg, abs_mul, abs_of_nonneg (bumpC2_mem_Icc z ρ w).1]
      exact (mul_le_mul (bumpC2_mem_Icc z ρ w).2 (hLS_bd w) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hinv_c : ContinuousOn (fun s : ℝ => ‖w - ξ s‖⁻¹) (Icc 0 1) := fun s hs =>
      ((continuous_const.sub (continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))).norm.continuousAt.inv₀
        (norm_pos_iff.2 (sub_ne_zero.2 (hoff s hs))).ne').continuousWithinAt
    have hlin_eq : ENNReal.ofReal (∫ s in (0 : ℝ)..1, ‖w - ξ s‖⁻¹) =
        ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖w - ξ s‖⁻¹ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal ((hinv_c.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ => by positivity)]
    rw [← hlin_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sub_mul, abs_mul]
    calc |Real.log (2 * ρ / ‖w - ζ‖) - Real.log (2 * ρ / ‖w - z‖)| * |-(η w * lapStar w)|
        ≤ (t * ∫ s in (0 : ℝ)..1, ‖w - ξ s‖⁻¹) * M_L :=
            mul_le_mul hbd_w hηL (abs_nonneg _) (mul_nonneg ht0.le
              (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity))
      _ = M_L * t * ∫ s in (0 : ℝ)..1, ‖w - ξ s‖⁻¹ := by ring
  have hle_e : ENNReal.ofReal |∫ w in ball z (2 * ρ),
      (Real.log (2 * ρ / ‖w - ζ‖) * (-(η w * lapStar w)) -
       Real.log (2 * ρ / ‖w - z‖) * (-(η w * lapStar w)))| ≤
      ENNReal.ofReal (2 * Real.pi * t * (3 * ρ * M_L)) := by
    calc ENNReal.ofReal |∫ w in ball z (2 * ρ), _|
        ≤ ENNReal.ofReal (∫ w in ball z (2 * ρ), |_|) :=
            ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
      _ = ∫⁻ w in ball z (2 * ρ), ENNReal.ofReal |_| :=
            ofReal_integral_eq_lintegral_ofReal (hi1.sub hi2).abs (ae_of_all _ fun _ => abs_nonneg _)
      _ ≤ ∫⁻ w in ball z (2 * ρ), ENNReal.ofReal (M_L * t) *
            ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖w - ξ s‖⁻¹ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (M_L * t) *
            ∫⁻ w in ball z (2 * ρ), ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖w - ξ s‖⁻¹ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M_L * t) * ENNReal.ofReal (6 * Real.pi * ρ) :=
            mul_le_mul_right htonelli _
      _ = ENNReal.ofReal (2 * Real.pi * t * (3 * ρ * M_L)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_e

/-- Pointwise Lipschitz bound on the cutoff Green kernel Kη along a short segment. -/
private lemma grad_I2_pt_bound {z w e : ℂ} {ρ t : ℝ} {η : ℂ → ℝ}
    (hρ0 : 0 < ρ) (ht0 : 0 < t) (htρ : t ≤ ρ / 4) (he : ‖e‖ = 1)
    (hge : ρ ≤ ‖w - z‖)
    (hη_bd : |dx η w| ≤ 4 / ρ ∧ |dy η w| ≤ 4 / ρ ∧ |lap η w| ≤ 36 / ρ ^ 2) :
    let ζ := z + (t : ℂ) * e
    let Kη : ℂ → ℂ → ℝ := fun w ξ =>
      2 * (((w.re - ξ.re) / ‖w - ξ‖ ^ 2) * dx η w + ((w.im - ξ.im) / ‖w - ξ‖ ^ 2) * dy η w) -
        Real.log (2 * ρ / ‖w - ξ‖) * lap η w
    |Kη w ζ - Kη w z| ≤ 264 * t / ρ ^ 3 := by
  intro ζ Kη
  set ξ : ℝ → ℂ := fun s => z + ((s * t : ℝ) : ℂ) * e
  have hdist_lo : ∀ s ∈ Icc (0 : ℝ) 1, ρ / 2 ≤ ‖w - ξ s‖ := fun s hs => by
    have h1 : ‖ξ s - z‖ ≤ ρ / 4 := by
      rw [show ξ s - z = ((s * t : ℝ) : ℂ) * e by ring, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hs.1 ht0.le), he, mul_one]
      nlinarith [hs.2]
    have h2 := norm_sub_norm_le (w - z) (ξ s - z)
    rw [show (w - z) - (ξ s - z) = w - ξ s by ring] at h2; linarith
  set g' : ℝ → ℝ := fun s =>
    let u := w - ξ s
    2 * t * ((-(e.re * dx η w + e.im * dy η w) * ‖u‖ ^ 2 +
        2 * (u.re * e.re + u.im * e.im) * (u.re * dx η w + u.im * dy η w)) / ‖u‖ ^ 4) -
      t * ((u.re * e.re + u.im * e.im) / ‖u‖ ^ 2) * lap η w
  have hhd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => Kη w (ξ r)) (g' s) s := fun s hs => by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hpos : 0 < ‖w - ξ s‖ := lt_of_lt_of_le (by linarith) (hdist_lo s hs)
    have hp : 0 < ‖w - ξ s‖ ^ 2 := sq_pos_of_pos hpos
    have hre_d : HasDerivAt (fun r : ℝ => (w - ξ r).re) (-(t * e.re)) s := by
      rw [show (fun r : ℝ => (w - ξ r).re) = fun r => (w.re - z.re) - r * (t * e.re) by
        funext r; simp [ξ, Complex.mul_re]; ring]
      exact ((hasDerivAt_const s _).sub ((hasDerivAt_id s).mul_const (t * e.re))).congr_deriv (by ring)
    have him_d : HasDerivAt (fun r : ℝ => (w - ξ r).im) (-(t * e.im)) s := by
      rw [show (fun r : ℝ => (w - ξ r).im) = fun r => (w.im - z.im) - r * (t * e.im) by
        funext r; simp [ξ, Complex.mul_im]; ring]
      exact ((hasDerivAt_const s _).sub ((hasDerivAt_id s).mul_const (t * e.im))).congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun r : ℝ => ‖w - ξ r‖ ^ 2)
        (-2 * t * ((w - ξ s).re * e.re + (w - ξ s).im * e.im)) s := by
      rw [show (fun r : ℝ => ‖w - ξ r‖ ^ 2) = fun r => (w - ξ r).re ^ 2 + (w - ξ r).im ^ 2 from
        funext fun r => norm_sq_eq_re_im _]
      exact ((hre_d.pow 2).add (him_d.pow 2)).congr_deriv (by ring)
    have hlin_d : HasDerivAt (fun r : ℝ => (w - ξ r).re * dx η w + (w - ξ r).im * dy η w)
        (-(t * (e.re * dx η w + e.im * dy η w))) s :=
      ((hre_d.mul_const _).add (him_d.mul_const _)).congr_deriv (by ring)
    have hterm1 : HasDerivAt (fun r : ℝ => 2 * (((w - ξ r).re / ‖w - ξ r‖ ^ 2) * dx η w +
        ((w - ξ r).im / ‖w - ξ r‖ ^ 2) * dy η w))
        (2 * t * ((-(e.re * dx η w + e.im * dy η w) * ‖w - ξ s‖ ^ 2 +
          2 * ((w - ξ s).re * e.re + (w - ξ s).im * e.im) *
            ((w - ξ s).re * dx η w + (w - ξ s).im * dy η w)) / ‖w - ξ s‖ ^ 4)) s := by
      have heq1 : (fun r : ℝ => 2 * (((w - ξ r).re / ‖w - ξ r‖ ^ 2) * dx η w +
          ((w - ξ r).im / ‖w - ξ r‖ ^ 2) * dy η w)) =
          fun r => 2 * (((w - ξ r).re * dx η w + (w - ξ r).im * dy η w) / ‖w - ξ r‖ ^ 2) :=
        funext fun r => by ring
      rw [heq1]
      exact ((hlin_d.div hsq_d hp.ne').const_mul 2).congr_deriv (by field_simp [hp.ne']; ring)
    have hterm2 : HasDerivAt (fun r : ℝ => Real.log (2 * ρ / ‖w - ξ r‖) * lap η w)
        (t * (((w - ξ s).re * e.re + (w - ξ s).im * e.im) / ‖w - ξ s‖ ^ 2) * lap η w) s := by
      exact (((hasDerivAt_const s (Real.log (2 * ρ))).sub ((hsq_d.log hp.ne').const_mul (1 / 2 : ℝ))).mul_const (lap η w)).congr_of_eventuallyEq
        (by
          have hopen : IsOpen {r : ℝ | 0 < ‖w - ξ r‖} :=
            isOpen_lt continuous_const (continuous_const.sub (continuous_const.add
              ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))).norm
          filter_upwards [hopen.mem_nhds hpos] with r (hr : 0 < ‖w - ξ r‖)
          dsimp only [Pi.sub_apply]
          rw [Real.log_div (by positivity) hr.ne', Real.log_pow]; ring)
        |>.congr_deriv (by field_simp [hp.ne']; ring)
    exact (hterm1.sub hterm2)
  have hξ_c : Continuous ξ :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hg'_c : ContinuousOn g' (Icc 0 1) := fun s hs => by
    have hpos : 0 < ‖w - ξ s‖ := lt_of_lt_of_le (by linarith) (hdist_lo s hs)
    have huc : Continuous (fun r => w - ξ r) := continuous_const.sub hξ_c
    have h4 : ‖w - ξ s‖ ^ 4 ≠ 0 := by positivity
    have h2 : ‖w - ξ s‖ ^ 2 ≠ 0 := by positivity
    exact ((continuousAt_const.mul
      ((((continuousAt_const.mul (huc.norm.pow 2).continuousAt).add
        ((continuousAt_const.mul (((Complex.continuous_re.comp huc).mul continuous_const).add
          ((Complex.continuous_im.comp huc).mul continuous_const)).continuousAt).mul
         (((Complex.continuous_re.comp huc).mul continuous_const).add
          ((Complex.continuous_im.comp huc).mul continuous_const)).continuousAt)).div
        (huc.norm.pow 4).continuousAt h4))).sub
      ((continuousAt_const.mul
        ((((Complex.continuous_re.comp huc).mul continuous_const).add
          ((Complex.continuous_im.comp huc).mul continuous_const)).continuousAt.div
         (huc.norm.pow 2).continuousAt h2)).mul continuousAt_const)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hg'_c.intervalIntegrable_of_Icc (by norm_num))
  have hval : Kη w ζ - Kη w z = ∫ s in (0 : ℝ)..1, g' s := by simpa [ξ] using hftc.symm
  rw [hval, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
  refine (intervalIntegral.integral_mono_on (by norm_num) (hg'_c.norm.intervalIntegrable_of_Icc (by norm_num))
    (intervalIntegrable_const (c := 264 * t / ρ ^ 3)) fun s hs => ?_).trans_eq (by simp)
  set u := w - ξ s
  have hu_lo : ρ / 2 ≤ ‖u‖ := hdist_lo s hs
  have hu_pos : 0 < ‖u‖ := by linarith
  obtain ⟨hηx_b, hηy_b, hηL_b⟩ := hη_bd
  have hsum_η : |dx η w| + |dy η w| ≤ 8 / ρ := by
    rw [show 8 / ρ = 4 / ρ + 4 / ρ by ring]; exact add_le_add hηx_b hηy_b
  have he_r : |e.re| ≤ 1 := (Complex.abs_re_le_norm e).trans_eq he
  have he_i : |e.im| ≤ 1 := (Complex.abs_im_le_norm e).trans_eq he
  have hcs_eu : |u.re * e.re + u.im * e.im| ≤ ‖u‖ := by
    have h1 : (u.re * e.re + u.im * e.im) ^ 2 ≤ ‖u‖ ^ 2 * ‖e‖ ^ 2 := by
      rw [norm_sq_eq_re_im, norm_sq_eq_re_im]; nlinarith [sq_nonneg (u.re * e.im - u.im * e.re)]
    rw [he, one_pow, mul_one] at h1
    nlinarith [sq_abs (u.re * e.re + u.im * e.im), abs_nonneg (u.re * e.re + u.im * e.im)]
  have hbd_eη : |e.re * dx η w + e.im * dy η w| ≤ 8 / ρ :=
    calc |e.re * dx η w + e.im * dy η w| ≤ |e.re| * |dx η w| + |e.im| * |dy η w| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 1 * |dx η w| + 1 * |dy η w| := by gcongr
      _ ≤ 8 / ρ := by linarith
  have hbd_uη : |u.re * dx η w + u.im * dy η w| ≤ ‖u‖ * (8 / ρ) :=
    calc |u.re * dx η w + u.im * dy η w| ≤ |u.re| * |dx η w| + |u.im| * |dy η w| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ ‖u‖ * |dx η w| + ‖u‖ * |dy η w| := add_le_add
          (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm u) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm u) (abs_nonneg _))
      _ ≤ ‖u‖ * (8 / ρ) := by nlinarith [hsum_η]
  have ht1 : |2 * t * ((-(e.re * dx η w + e.im * dy η w) * ‖u‖ ^ 2 +
        2 * (u.re * e.re + u.im * e.im) * (u.re * dx η w + u.im * dy η w)) / ‖u‖ ^ 4)| ≤ 192 * t / ρ ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t), abs_div, abs_of_pos (by positivity : 0 < ‖u‖ ^ 4)]
    have hnum : |-(e.re * dx η w + e.im * dy η w) * ‖u‖ ^ 2 +
        2 * (u.re * e.re + u.im * e.im) * (u.re * dx η w + u.im * dy η w)| ≤ 24 / ρ * ‖u‖ ^ 2 := by
      calc _ ≤ |e.re * dx η w + e.im * dy η w| * ‖u‖ ^ 2 +
              2 * |u.re * e.re + u.im * e.im| * |u.re * dx η w + u.im * dy η w| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hu_pos)]
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (8 / ρ) * ‖u‖ ^ 2 + 2 * ‖u‖ * (‖u‖ * (8 / ρ)) := by gcongr
        _ = 24 / ρ * ‖u‖ ^ 2 := by ring
    calc 2 * t * (|_| / ‖u‖ ^ 4) ≤ 2 * t * ((24 / ρ * ‖u‖ ^ 2) / ‖u‖ ^ 4) := by gcongr
      _ = 48 * t / (ρ * ‖u‖ ^ 2) := by field_simp [hρ0.ne', hu_pos.ne']; ring
      _ ≤ 48 * t / (ρ * (ρ / 2) ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hu_lo 2) hρ0.le)
      _ = 192 * t / ρ ^ 3 := by field_simp [hρ0.ne']; ring
  have ht2 : |t * ((u.re * e.re + u.im * e.im) / ‖u‖ ^ 2) * lap η w| ≤ 72 * t / ρ ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos ht0, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
    calc t * (|u.re * e.re + u.im * e.im| / ‖u‖ ^ 2) * |lap η w|
        ≤ t * (‖u‖ / ‖u‖ ^ 2) * (36 / ρ ^ 2) := by gcongr
      _ = 36 * t / (ρ ^ 2 * ‖u‖) := by field_simp [hρ0.ne', hu_pos.ne']
      _ ≤ 36 * t / (ρ ^ 2 * (ρ / 2)) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = 72 * t / ρ ^ 3 := by field_simp [hρ0.ne']; ring
  rw [Real.norm_eq_abs]
  calc |g' s| ≤ _ + _ := abs_sub _ _
    _ ≤ 192 * t / ρ ^ 3 + 72 * t / ρ ^ 3 := add_le_add ht1 ht2
    _ = 264 * t / ρ ^ 3 := by ring

/-- Auxiliary bound on the cutoff annulus term I2 with abstract cutoff η (prevents whnf unfolding bumpC2). -/
private lemma grad_I2_bound_aux {z e : ℂ} {ρ t M_φ : ℝ} {φStar η : ℂ → ℝ}
    (hρ0 : 0 < ρ) (ht0 : 0 < t) (htρ : t ≤ ρ / 4) (he : ‖e‖ = 1)
    (hMφ0 : 0 ≤ M_φ) (hφS_c : ContinuousOn φStar (closedBall z (2 * ρ)))
    (hφS_bd : ∀ w : ℂ, |φStar w| ≤ M_φ)
    (hη_cd : ContDiff ℝ 2 η)
    (hη_van : ∀ w ∈ ball z ρ, dx η w = 0 ∧ dy η w = 0 ∧ lap η w = 0)
    (hη_bd : ∀ w : ℂ, |dx η w| ≤ 4 / ρ ∧ |dy η w| ≤ 4 / ρ ∧ |lap η w| ≤ 36 / ρ ^ 2) :
    let ζ := z + (t : ℂ) * e
    let Kη : ℂ → ℂ → ℝ := fun w ξ =>
      2 * (((w.re - ξ.re) / ‖w - ξ‖ ^ 2) * dx η w + ((w.im - ξ.im) / ‖w - ξ‖ ^ 2) * dy η w) -
        Real.log (2 * ρ / ‖w - ξ‖) * lap η w
    |(∫ w in ball z (2 * ρ), φStar w * Kη w ζ) - (∫ w in ball z (2 * ρ), φStar w * Kη w z)| ≤
      2 * Real.pi * t * (528 * M_φ / ρ) := by
  intro ζ Kη
  have hηx_c := (contDiff_dx (n := 1) hη_cd).continuous
  have hηy_c := (contDiff_dy (n := 1) hη_cd).continuous
  have hηL_c : Continuous (lap η) :=
    (contDiff_dx (n := 0) (contDiff_dx (n := 1) hη_cd)).continuous.add
      (contDiff_dy (n := 0) (contDiff_dy (n := 1) hη_cd)).continuous
  have hK_c : ∀ ξ₀ : ℂ, ‖ξ₀ - z‖ ≤ ρ / 4 →
      ContinuousOn (fun w => φStar w * Kη w ξ₀) (closedBall z (2 * ρ) \ ball z ρ) := by
    intro ξ₀ hξ₀
    refine (hφS_c.mono sdiff_subset).mul fun w hw => ?_
    have hge : ρ ≤ ‖w - z‖ := not_lt.1 fun hlt => hw.2 (by rw [mem_ball, dist_eq_norm]; exact hlt)
    have hpos : 0 < ‖w - ξ₀‖ := by
      have h2 := norm_sub_norm_le (w - z) (ξ₀ - z)
      rw [show (w - z) - (ξ₀ - z) = w - ξ₀ by ring] at h2; linarith
    have huc : Continuous (fun v : ℂ => v - ξ₀) := continuous_id.sub continuous_const
    have hp2 : ‖w - ξ₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
    have h1c : ContinuousAt (fun v : ℂ => (v.re - ξ₀.re) / ‖v - ξ₀‖ ^ 2) w :=
      ((Complex.continuous_re.comp huc).continuousAt).div (huc.norm.pow 2).continuousAt hp2
    have h2c : ContinuousAt (fun v : ℂ => (v.im - ξ₀.im) / ‖v - ξ₀‖ ^ 2) w :=
      ((Complex.continuous_im.comp huc).continuousAt).div (huc.norm.pow 2).continuousAt hp2
    have hlog_c : ContinuousAt (fun v : ℂ => Real.log (2 * ρ / ‖v - ξ₀‖)) w :=
      ContinuousAt.log (continuousAt_const.div huc.norm.continuousAt hpos.ne') (div_ne_zero (by positivity) hpos.ne')
    have hK_at : ContinuousAt (fun v => Kη v ξ₀) w :=
      (continuousAt_const.mul ((h1c.mul hηx_c.continuousAt).add (h2c.mul hηy_c.continuousAt))).sub
        (hlog_c.mul hηL_c.continuousAt)
    exact hK_at.continuousWithinAt
  have hrest_eq : ∀ ξ₀ : ℂ, ‖ξ₀ - z‖ ≤ ρ / 4 →
      ∫ w in ball z (2 * ρ), φStar w * Kη w ξ₀ =
        ∫ w in ball z (2 * ρ) \ ball z ρ, φStar w * Kη w ξ₀ := fun ξ₀ _ => by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator (measurableSet_ball.diff measurableSet_ball)]
    congr 1; funext w
    by_cases hw : w ∈ ball z (2 * ρ)
    · by_cases hin : w ∈ ball z ρ
      · obtain ⟨h1, h2, h3⟩ := hη_van w hin
        have hnot : w ∉ ball z (2 * ρ) \ ball z ρ := fun h => h.2 hin
        rw [indicator_of_mem hw, indicator_of_notMem hnot]; dsimp only [Kη]; simp [h1, h2, h3]
      · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ ball z (2 * ρ) \ ball z ρ from ⟨hw, hin⟩)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ ball z (2 * ρ) \ ball z ρ from fun h => hw h.1)]
  have hζ_d : ‖ζ - z‖ ≤ ρ / 4 := by
    rw [show ζ - z = (t : ℂ) * e by ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, he, mul_one]; exact htρ
  rw [hrest_eq ζ hζ_d, hrest_eq z (by simp; positivity)]
  have hi_ζ : IntegrableOn (fun w => φStar w * Kη w ζ) (ball z (2 * ρ) \ ball z ρ) volume :=
    ((hK_c ζ hζ_d).integrableOn_compact ((isCompact_closedBall z (2 * ρ)).diff isOpen_ball)).mono_set
      (sdiff_subset_sdiff_left ball_subset_closedBall)
  have hi_z : IntegrableOn (fun w => φStar w * Kη w z) (ball z (2 * ρ) \ ball z ρ) volume :=
    ((hK_c z (by simp; positivity)).integrableOn_compact ((isCompact_closedBall z (2 * ρ)).diff isOpen_ball)).mono_set
      (sdiff_subset_sdiff_left ball_subset_closedBall)
  rw [← integral_sub hi_ζ hi_z]
  have hpt : ∀ w ∈ ball z (2 * ρ) \ ball z ρ, |φStar w * Kη w ζ - φStar w * Kη w z| ≤ M_φ * (264 * t / ρ ^ 3) := by
    intro w hw
    have hge : ρ ≤ ‖w - z‖ := not_lt.1 fun hlt => hw.2 (by rw [mem_ball, dist_eq_norm]; exact hlt)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hφS_bd w) (grad_I2_pt_bound hρ0 ht0 htρ he hge (hη_bd w)) (abs_nonneg _) hMφ0
  have hfin_a : IsFiniteMeasure (volume.restrict (ball z (2 * ρ) \ ball z ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (sdiff_subset.trans ball_subset_closedBall))
          (isCompact_closedBall z (2 * ρ)).measure_lt_top⟩
  calc |∫ w in ball z (2 * ρ) \ ball z ρ, (φStar w * Kη w ζ - φStar w * Kη w z)|
      ≤ ∫ w in ball z (2 * ρ) \ ball z ρ, |φStar w * Kη w ζ - φStar w * Kη w z| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in ball z (2 * ρ) \ ball z ρ, M_φ * (264 * t / ρ ^ 3) :=
          setIntegral_mono_on (hi_ζ.sub hi_z).abs (integrable_const _) (measurableSet_ball.diff measurableSet_ball) hpt
    _ = M_φ * (264 * t / ρ ^ 3) * volume.real (ball z (2 * ρ) \ ball z ρ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ M_φ * (264 * t / ρ ^ 3) * volume.real (ball z (2 * ρ)) :=
          mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset
            (lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall z (2 * ρ)).measure_lt_top).ne)
            (by positivity)
    _ = 2 * Real.pi * t * (528 * M_φ / ρ) := by
          rw [volume_real_ball z (by linarith : 0 ≤ 2 * ρ)]; field_simp [hρ0.ne']; ring

/-- Bound on the cutoff annulus term I2 in the gradient estimate. -/
private lemma grad_I2_bound {z e : ℂ} {ρ t M_φ : ℝ} {φStar : ℂ → ℝ}
    (hρ0 : 0 < ρ) (ht0 : 0 < t) (htρ : t ≤ ρ / 4) (he : ‖e‖ = 1)
    (hMφ0 : 0 ≤ M_φ) (hφS_c : ContinuousOn φStar (closedBall z (2 * ρ)))
    (hφS_bd : ∀ w : ℂ, |φStar w| ≤ M_φ) :
    let ζ := z + (t : ℂ) * e
    let η := bumpC2 z ρ
    let Kη : ℂ → ℂ → ℝ := fun w ξ =>
      2 * (((w.re - ξ.re) / ‖w - ξ‖ ^ 2) * dx η w + ((w.im - ξ.im) / ‖w - ξ‖ ^ 2) * dy η w) -
        Real.log (2 * ρ / ‖w - ξ‖) * lap η w
    |(∫ w in ball z (2 * ρ), φStar w * Kη w ζ) - (∫ w in ball z (2 * ρ), φStar w * Kη w z)| ≤
      2 * Real.pi * t * (528 * M_φ / ρ) := by
  have hη_van : ∀ w ∈ ball z ρ, dx (bumpC2 z ρ) w = 0 ∧ dy (bumpC2 z ρ) w = 0 ∧ lap (bumpC2 z ρ) w = 0 := by
    intro w hw
    have hev : bumpC2 z ρ =ᶠ[𝓝 w] fun _ => 1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu =>
        bumpC2_eq_one hρ0 (by simpa [mem_ball, dist_eq_norm] using hu : ‖u - z‖ < ρ).le
    have hx : dx (bumpC2 z ρ) =ᶠ[𝓝 w] fun _ => 0 :=
      (eventually_eventually_nhds.2 hev).mono fun u hu => by
        have htx : Tendsto (fun s : ℝ => u + (s : ℂ)) (𝓝 0) (𝓝 u) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add u
        have h1 : (fun s : ℝ => bumpC2 z ρ (u + (s : ℂ))) =ᶠ[𝓝 0] fun _ => 1 := htx.eventually hu
        change deriv (fun s : ℝ => bumpC2 z ρ (u + (s : ℂ))) 0 = 0
        rw [h1.deriv_eq]; simp
    have hy : dy (bumpC2 z ρ) =ᶠ[𝓝 w] fun _ => 0 :=
      (eventually_eventually_nhds.2 hev).mono fun u hu => by
        have hty : Tendsto (fun s : ℝ => u + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 u) := by
          simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add u
        have h1 : (fun s : ℝ => bumpC2 z ρ (u + Complex.I * (s : ℂ))) =ᶠ[𝓝 0] fun _ => 1 := hty.eventually hu
        change deriv (fun s : ℝ => bumpC2 z ρ (u + Complex.I * (s : ℂ))) 0 = 0
        rw [h1.deriv_eq]; simp
    have hxx : dx (dx (bumpC2 z ρ)) w = 0 := by
      have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add w
      have h1 : (fun s : ℝ => dx (bumpC2 z ρ) (w + (s : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := htx.eventually hx
      change deriv (fun s : ℝ => dx (bumpC2 z ρ) (w + (s : ℂ))) 0 = 0
      rw [h1.deriv_eq]; simp
    have hyy : dy (dy (bumpC2 z ρ)) w = 0 := by
      have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
        simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add w
      have h1 : (fun s : ℝ => dy (bumpC2 z ρ) (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := hty.eventually hy
      change deriv (fun s : ℝ => dy (bumpC2 z ρ) (w + Complex.I * (s : ℂ))) 0 = 0
      rw [h1.deriv_eq]; simp
    exact ⟨hx.eq_of_nhds, hy.eq_of_nhds, by unfold lap; rw [hxx, hyy]; norm_num⟩
  exact grad_I2_bound_aux hρ0 ht0 htρ he hMφ0 hφS_c hφS_bd (bumpC2_contDiff z ρ) hη_van (fun w => bumpC2_deriv_bounds hρ0 w)

private lemma dot_unit_norm (a b : ℝ) (hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2)) :
    a / Real.sqrt (a ^ 2 + b ^ 2) * a + b / Real.sqrt (a ^ 2 + b ^ 2) * b = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hr2 : a ^ 2 + b ^ 2 = Real.sqrt (a ^ 2 + b ^ 2) ^ 2 :=
    (Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))).symm
  calc a / Real.sqrt (a ^ 2 + b ^ 2) * a + b / Real.sqrt (a ^ 2 + b ^ 2) * b
      = (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2) := by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sq, sq]
    _ = Real.sqrt (a ^ 2 + b ^ 2) ^ 2 / Real.sqrt (a ^ 2 + b ^ 2) := congrArg (· / Real.sqrt (a ^ 2 + b ^ 2)) hr2
    _ = Real.sqrt (a ^ 2 + b ^ 2) := by rw [sq, mul_div_cancel_right₀ _ hpos.ne']

private lemma tendsto_abs_div_of_hasDerivAt {f : ℝ → ℝ} {g : ℝ} (hd : HasDerivAt f g 0) :
    Tendsto (fun t : ℝ => |f t - f 0| / t) (𝓝[>] 0) (𝓝 |g|) := by
  have hslope : Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] 0) (𝓝 g) :=
    hd.tendsto_slope_zero_right.congr fun t => by
      rw [smul_eq_mul, zero_add, div_eq_inv_mul]
  exact (continuous_abs.continuousAt.tendsto.comp hslope).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by
      dsimp only [Function.comp_apply]; rw [abs_div, abs_of_pos ht])

/-- Gradient bound from Green's representation with Kelvin reflection (interior + boundary by continuity). -/
lemma grad_bound_of_kelvin_lap {z₀ : ℂ} {ρ M_φ M_L : ℝ} {φ φx φy φL : ℂ → ℝ}
    (hz₀ : z₀ ∈ closure unitDisk) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ 1 / 8)
    (hMφ0 : 0 ≤ M_φ) (hML0 : 0 ≤ M_L)
    (hφ_cd : ContDiffOn ℝ 2 φ unitDisk)
    (hφ_c : ContinuousOn φ (closure unitDisk))
    (hφx_c : ContinuousOn φx (closure unitDisk))
    (hφy_c : ContinuousOn φy (closure unitDisk))
    (hφL_c : ContinuousOn φL (closure unitDisk))
    (hφx_eq : ∀ w ∈ unitDisk, dx φ w = φx w)
    (hφy_eq : ∀ w ∈ unitDisk, dy φ w = φy w)
    (hφL_eq : ∀ w ∈ unitDisk, lap φ w = φL w)
    (hbdry : ∀ w ∈ frontier unitDisk, w.re * φx w + w.im * φy w = 0)
    (hφ_bd : ∀ w ∈ closure unitDisk, |φ w| ≤ M_φ)
    (hL_bd : ∀ w ∈ closure unitDisk, |φL w| ≤ M_L) :
    Real.sqrt (φx z₀ ^ 2 + φy z₀ ^ 2) ≤ 3 * ρ * M_L + 528 * M_φ / ρ := by
  have hint_bd : ∀ z ∈ unitDisk, Real.sqrt (φx z ^ 2 + φy z ^ 2) ≤ 3 * ρ * M_L + 528 * M_φ / ρ := by
    intro z hz
    set g := Real.sqrt (φx z ^ 2 + φy z ^ 2)
    by_cases hg0 : g = 0
    · rw [hg0]; positivity
    have hg_pos : 0 < g := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hg0)
    set e : ℂ := ((φx z / g : ℝ) : ℂ) + Complex.I * ((φy z / g : ℝ) : ℂ)
    have he_re : e.re = φx z / g := by simp [e]
    have he_im : e.im = φy z / g := by simp [e]
    have he_norm : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by
        rw [norm_sq_eq_re_im, he_re, he_im]
        have hg2 : g ^ 2 = φx z ^ 2 + φy z ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hg_pos.ne']; linarith
      nlinarith [norm_nonneg e]
    set φStar := fun w : ℂ => if ‖w‖ ≤ 1 then φ w else φ (kelvin w)
    set lapStar := fun w : ℂ => if ‖w‖ ≤ 1 then φL w else ‖w‖⁻¹ ^ 4 * φL (kelvin w)
    have hφS_bd : ∀ w : ℂ, |φStar w| ≤ M_φ := fun w => by
      dsimp only [φStar]; split_ifs with hle
      · exact hφ_bd w (by rw [unitDisk_closure, mem_closedBall_zero_iff]; exact hle)
      · exact hφ_bd (kelvin w) (by
          rw [unitDisk_closure, mem_closedBall_zero_iff, kelvin_norm]
          exact inv_le_one_of_one_le₀ (not_le.1 hle).le)
    have hLS_bd : ∀ w : ℂ, |lapStar w| ≤ M_L := fun w => by
      dsimp only [lapStar]; split_ifs with hle
      · exact hL_bd w (by rw [unitDisk_closure, mem_closedBall_zero_iff]; exact hle)
      · have hw1 : 1 < ‖w‖ := not_le.1 hle
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc ‖w‖⁻¹ ^ 4 * |φL (kelvin w)| ≤ 1 ^ 4 * M_L := by
              gcongr
              · exact inv_le_one_of_one_le₀ hw1.le
              · exact hL_bd (kelvin w) (by
                  rw [unitDisk_closure, mem_closedBall_zero_iff, kelvin_norm]
                  exact inv_le_one_of_one_le₀ hw1.le)
          _ = M_L := by norm_num
    have hzn : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
    have hcb_sub_3 : closedBall z (2 * ρ) ⊆ closedBall (0 : ℂ) 3 := fun w hw => by
      rw [mem_closedBall_zero_iff]
      have : ‖w - z‖ ≤ 2 * ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
      calc ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
        _ ≤ 3 := by linarith
    have hφS_c : ContinuousOn φStar (closedBall z (2 * ρ)) := (kelvin_ext_continuousOn hφ_c).mono hcb_sub_3
    have hLS_c : ContinuousOn lapStar (closedBall z (2 * ρ)) := by
      have hLext := kelvin_ext_continuousOn hφL_c
      have hsc : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then (1 : ℝ) else ‖w‖⁻¹ ^ 4) (closedBall (0 : ℂ) 3) := by
        have h1 : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then (1 : ℝ) else ‖w‖⁻¹ ^ 4) (closedBall (0 : ℂ) 1) :=
          (continuousOn_const (c := (1 : ℝ))).congr fun w hw => by
            dsimp only; rw [ite_eq_left (by simpa [mem_closedBall_zero_iff] using hw)]
        have h2 : ContinuousOn (fun w : ℂ => if ‖w‖ ≤ 1 then (1 : ℝ) else ‖w‖⁻¹ ^ 4)
            (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) :=
          ((continuous_norm.continuousOn.inv₀ fun w hw => fun h0 => by
            have : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
            rw [h0] at this; norm_num at this).pow 4).congr fun w hw => by
              have hw1 : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff, not_lt] using hw.2
              split_ifs with hle
              · dsimp only [Pi.pow_apply, Pi.inv_apply]; rw [le_antisymm hle hw1]; norm_num
              · rfl
        have hunion : closedBall (0 : ℂ) 3 = closedBall (0 : ℂ) 1 ∪ (closedBall (0 : ℂ) 3 \ ball (0 : ℂ) 1) := by
          ext w; simp only [mem_union, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
          exact ⟨fun hw => by by_cases h : ‖w‖ ≤ 1; exact Or.inl h; exact Or.inr ⟨hw, by linarith⟩,
            fun h => h.elim (fun h1 => by linarith) (fun h2 => h2.1)⟩
        rw [hunion]; exact h1.union_of_isClosed h2 isClosed_closedBall (isClosed_closedBall.sdiff isOpen_ball)
      exact ((hsc.mul hLext).congr fun w _ => by
        dsimp only [lapStar, Pi.mul_apply]; by_cases h1 : ‖w‖ ≤ 1 <;> simp [h1]).mono hcb_sub_3
    set δ := min (ρ / 4) ((1 - ‖z‖) / 2)
    have hδ_pos : 0 < δ := by positivity
    have hdiff_bd : ∀ t : ℝ, 0 < t → t ≤ δ →
        |φ (z + (t : ℂ) * e) - φ z| / t ≤ 3 * ρ * M_L + 528 * M_φ / ρ := fun t ht0 htδ => by
      set ζ := z + (t : ℂ) * e
      have htρ : t ≤ ρ / 4 := htδ.trans (min_le_left _ _)
      have ht1 : t ≤ (1 - ‖z‖) / 2 := htδ.trans (min_le_right _ _)
      have hζ_D : ζ ∈ unitDisk := by
        rw [unitDisk, mem_ball_zero_iff]
        calc ‖ζ‖ ≤ ‖z‖ + ‖(t : ℂ) * e‖ := norm_add_le _ _
          _ = ‖z‖ + t := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, he_norm, mul_one]
          _ < 1 := by linarith
      have hζ_b : ζ ∈ ball z (ρ / 2) := by
        rw [mem_ball, dist_eq_norm, show ζ - z = (t : ℂ) * e by ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, he_norm, mul_one]; linarith
      have hr_ζ := green_repr_kelvin_ball (subset_closure hz) hρ0 hρ8 hζ_b
        hφ_cd hφ_c hφx_c hφy_c hφL_c hφx_eq hφy_eq hφL_eq hbdry
      have hr_z := green_repr_kelvin_ball (subset_closure hz) hρ0 hρ8 (mem_ball_self (by linarith))
        hφ_cd hφ_c hφx_c hφy_c hφL_c hφx_eq hφy_eq hφL_eq hbdry
      dsimp only at hr_ζ hr_z
      have hζ1 : ‖ζ‖ ≤ 1 := (by simpa [unitDisk, mem_ball_zero_iff] using hζ_D : ‖ζ‖ < 1).le
      simp only [ite_eq_left hζ1] at hr_ζ
      simp only [ite_eq_left hzn.le] at hr_z
      have hI1 := grad_I1_bound hρ0 hρ8 ht0 htρ he_norm hML0 hLS_c hLS_bd
      have hI2 := grad_I2_bound hρ0 ht0 htρ he_norm hMφ0 hφS_c hφS_bd
      have hmain : 2 * Real.pi * |φ ζ - φ z| ≤ 2 * Real.pi * t * (3 * ρ * M_L + 528 * M_φ / ρ) := by
        have hsub : 2 * Real.pi * (φ ζ - φ z) =
            ((∫ w in ball z (2 * ρ), Real.log (2 * ρ / ‖w - ζ‖) * (-(bumpC2 z ρ w * lapStar w))) -
             (∫ w in ball z (2 * ρ), Real.log (2 * ρ / ‖w - z‖) * (-(bumpC2 z ρ w * lapStar w)))) -
            ((∫ w in ball z (2 * ρ), φStar w *
                (2 * (((w.re - ζ.re) / ‖w - ζ‖ ^ 2) * dx (bumpC2 z ρ) w +
                  ((w.im - ζ.im) / ‖w - ζ‖ ^ 2) * dy (bumpC2 z ρ) w) -
                  Real.log (2 * ρ / ‖w - ζ‖) * lap (bumpC2 z ρ) w)) -
             (∫ w in ball z (2 * ρ), φStar w *
                (2 * (((w.re - z.re) / ‖w - z‖ ^ 2) * dx (bumpC2 z ρ) w +
                  ((w.im - z.im) / ‖w - z‖ ^ 2) * dy (bumpC2 z ρ) w) -
                  Real.log (2 * ρ / ‖w - z‖) * lap (bumpC2 z ρ) w))) := by
          rw [mul_sub, hr_ζ, hr_z]; dsimp only [φStar, lapStar]; ring
        have h1 : |2 * Real.pi * (φ ζ - φ z)| = 2 * Real.pi * |φ ζ - φ z| := by
          rw [abs_mul, abs_of_pos (by positivity)]
        rw [← h1, hsub]
        exact (abs_sub _ _).trans ((add_le_add hI1 hI2).trans_eq (by ring))
      rw [div_le_iff₀ ht0]
      nlinarith [Real.pi_pos]
    have hderiv : HasDerivAt (fun t : ℝ => φ (z + (t : ℂ) * e)) g 0 := by
      have hd := (hφ_cd.contDiffAt (unitDisk_isOpen.mem_nhds hz)).differentiableAt (by norm_num)
      have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ) * e) e 0 := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        have : (fun s : ℝ => z + ((0 + s : ℝ) : ℂ) * e - (z + ((0 : ℝ) : ℂ) * e) - s • e) = fun _ => 0 := by
          funext s; rw [Complex.real_smul]; push_cast; ring
        rw [this]; exact Asymptotics.isLittleO_zero _ _
      have hd' : HasFDerivAt φ (fderiv ℝ φ z) (z + ((0 : ℝ) : ℂ) * e) := by simpa using hd.hasFDerivAt
      refine (hd'.comp_hasDerivAt 0 hlin).congr_deriv ?_
      have he_dec : e = e.re • (1 : ℂ) + e.im • Complex.I := by apply Complex.ext <;> simp
      calc (fderiv ℝ φ z) e = (fderiv ℝ φ z) (e.re • (1 : ℂ) + e.im • Complex.I) := congrArg _ he_dec
        _ = e.re * φx z + e.im * φy z := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                ← dx_eq_fderiv hd, ← dy_eq_fderiv hd, hφx_eq z hz, hφy_eq z hz]
        _ = g := by rw [he_re, he_im]; exact dot_unit_norm (φx z) (φy z) hg_pos
    have hlim : Tendsto (fun t : ℝ => |φ (z + (t : ℂ) * e) - φ z| / t) (𝓝[>] 0) (𝓝 |g|) := by
      simpa [Complex.ofReal_zero] using tendsto_abs_div_of_hasDerivAt hderiv
    have hle : |g| ≤ 3 * ρ * M_L + 528 * M_φ / ρ :=
      le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun t ht =>
        hdiff_bd t ht.1 ht.2.le)
    rwa [abs_of_pos hg_pos] at hle
  have hcl : IsClosed {z ∈ closure unitDisk | Real.sqrt (φx z ^ 2 + φy z ^ 2) ≤ 3 * ρ * M_L + 528 * M_φ / ρ} := by
    have hc : ContinuousOn (fun z => Real.sqrt (φx z ^ 2 + φy z ^ 2)) (closure unitDisk) :=
      Real.continuous_sqrt.comp_continuousOn ((hφx_c.pow 2).add (hφy_c.pow 2))
    exact hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  exact (hcl.closure_subset_iff.2 (fun z hz => ⟨subset_closure hz, hint_bd z hz⟩) hz₀).2

/-- Elementary energy upper bound for any minimizer via the constant-field Meissner trial state. -/
lemma minim_energy_le {K h : ℝ} {U : Field} (hmin : minimF K h U) :
    glE K h U ≤ h ^ 2 / 2 := by
  set W : Field := (fun _ => (1 : ℂ), fun z => -z.im * (h / 2), fun z => z.re * (h / 2))
  have hW_ok : okF W :=
    ⟨contDiff_const,
     Complex.imCLM.contDiff.neg.mul contDiff_const,
     Complex.reCLM.contDiff.mul contDiff_const⟩
  have hle : glE K h U ≤ glE K h W := hmin.2 W hW_ok
  have hval : ∀ z ∈ unitDisk, glG K h W z ≤ h ^ 2 / 8 := fun z hz => by
    have hz1 : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
    have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg z]
    have hB : magB W z = h := by
      unfold magB dx dy; dsimp only [W]
      have h1 : deriv (fun t : ℝ => (z + (t : ℂ)).re * (h / 2)) 0 = h / 2 := by
        rw [show (fun t : ℝ => (z + (t : ℂ)).re * (h / 2)) = fun t => (z.re + t) * (h / 2) by funext t; simp]
        simp
      have h2 : deriv (fun t : ℝ => -(z + Complex.I * (t : ℂ)).im * (h / 2)) 0 = -(h / 2) := by
        rw [show (fun t : ℝ => -(z + Complex.I * (t : ℂ)).im * (h / 2)) = fun t => -(z.im + t) * (h / 2) by funext t; simp]
        simp
      rw [h1, h2]; ring
    have hX : ‖covX W z‖ ^ 2 = z.im ^ 2 * h ^ 2 / 4 := by
      unfold covX; dsimp only [W]
      simp only [deriv_const, zero_sub, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one, mul_pow, sq_abs]
      ring
    have hY : ‖covY W z‖ ^ 2 = z.re ^ 2 * h ^ 2 / 4 := by
      unfold covY; dsimp only [W]
      simp only [deriv_const, zero_sub, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one, mul_pow, sq_abs]
      ring
    unfold glG; rw [hB, hX, hY]; dsimp only [W]; rw [norm_one]; nlinarith
  have hfin : IsFiniteMeasure (volume.restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) unitDisk_isCompact_closure.measure_lt_top⟩
  have hW_int : IntegrableOn (glG K h W) unitDisk volume := by
    have hcont : Continuous (glG K h W) := by
      have h1 : ∀ z, covX W z = -Complex.I * ((-z.im * (h / 2) : ℝ) : ℂ) := fun z => by
        unfold covX; dsimp only [W]; rw [deriv_const]; ring
      have h2 : ∀ z, covY W z = -Complex.I * ((z.re * (h / 2) : ℝ) : ℂ) := fun z => by
        unfold covY; dsimp only [W]; rw [deriv_const]; ring
      have h3 : ∀ z, magB W z = h := fun z => by
        unfold magB dx dy; dsimp only [W]
        have hx : deriv (fun t : ℝ => (z + (t : ℂ)).re * (h / 2)) 0 = h / 2 := by
          rw [show (fun t : ℝ => (z + (t : ℂ)).re * (h / 2)) = fun t => (z.re + t) * (h / 2) by funext t; simp]
          simp
        have hy : deriv (fun t : ℝ => -(z + Complex.I * (t : ℂ)).im * (h / 2)) 0 = -(h / 2) := by
          rw [show (fun t : ℝ => -(z + Complex.I * (t : ℂ)).im * (h / 2)) = fun t => -(z.im + t) * (h / 2) by funext t; simp]
          simp
        rw [hx, hy]; ring
      unfold glG; simp_rw [h1, h2, h3]; dsimp only [W]
      exact ((((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.neg.mul continuous_const))).norm.pow 2).add
        ((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.mul continuous_const))).norm.pow 2)).add
        continuous_const |>.add continuous_const).div_const 2
    exact (hcont.continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
  have hmono := setIntegral_mono_on hW_int (integrable_const (h ^ 2 / 8)) unitDisk_isOpen.measurableSet hval
  rw [setIntegral_const, smul_eq_mul,
      show volume.real unitDisk = Real.pi by
        have := volume_real_ball (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 1)
        simpa [unitDisk] using this] at hmono
  exact hle.trans (hmono.trans (by nlinarith [Real.pi_lt_four, sq_nonneg h]))

/-- C^1 Poincaré homotopy lemma on unitDisk (only requires ContDiffOn ℝ 1!). -/
lemma homotopy_hasFDerivAt_c1 {ωx ωy : ℂ → ℝ}
    (hωx : ContDiffOn ℝ 1 ωx unitDisk) (hωy : ContDiffOn ℝ 1 ωy unitDisk)
    (hcurl : ∀ w ∈ unitDisk, dx ωy w = dy ωx w)
    {z : ℂ} (hz : z ∈ unitDisk) :
    HasFDerivAt (fun w => ∫ t in (0 : ℝ)..1, (w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w)))
      (ωx z • Complex.reCLM + ωy z • Complex.imCLM) z := by
  have hz_lt : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
  set R := (‖z‖ + 1) / 2
  have hz_R : ‖z‖ < R := by dsimp only [R]; linarith
  have hR_1 : R < 1 := by dsimp only [R]; linarith
  set δ := (R - ‖z‖) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hcb_sub : closedBall (0 : ℂ) R ⊆ unitDisk := fun w hw => by
    rw [unitDisk, mem_ball_zero_iff]
    exact lt_of_le_of_lt (by simpa [mem_closedBall_zero_iff] using hw) hR_1
  have hmem_cb : ∀ w ∈ ball z δ, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ closedBall (0 : ℂ) R :=
    fun w hw t ht => by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hw' : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
      have hwn : ‖w‖ ≤ R := by
        calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
          _ ≤ R := by dsimp only [δ] at hw'; linarith
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hwn
  have hωx_da : ∀ w ∈ unitDisk, DifferentiableAt ℝ ωx w := fun w hw =>
    (hωx.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
  have hωy_da : ∀ w ∈ unitDisk, DifferentiableAt ℝ ωy w := fun w hw =>
    (hωy.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
  have hf_dx_c : ContinuousOn (fderiv ℝ ωx) unitDisk :=
    (hωx.fderiv_of_isOpen unitDisk_isOpen (m := 0) (by norm_num)).continuousOn
  have hf_dy_c : ContinuousOn (fderiv ℝ ωy) unitDisk :=
    (hωy.fderiv_of_isOpen unitDisk_isOpen (m := 0) (by norm_num)).continuousOn
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨Mx0, hMx0⟩ := hK.exists_bound_of_continuousOn (hωx.continuousOn.mono hcb_sub)
  obtain ⟨My0, hMy0⟩ := hK.exists_bound_of_continuousOn (hωy.continuousOn.mono hcb_sub)
  obtain ⟨Mx1, hMx1⟩ := hK.exists_bound_of_continuousOn (hf_dx_c.mono hcb_sub)
  obtain ⟨My1, hMy1⟩ := hK.exists_bound_of_continuousOn (hf_dy_c.mono hcb_sub)
  set B : ℝ := max Mx0 0 + max My0 0 + R * (max Mx1 0 + max My1 0)
  set g : ℂ → ℝ → ℝ := fun w t => w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w)
  set g' : ℂ → ℝ → (ℂ →L[ℝ] ℝ) := fun w t =>
    ωx ((t : ℂ) * w) • Complex.reCLM + ωy ((t : ℂ) * w) • Complex.imCLM +
    (w.re * t) • (fderiv ℝ ωx ((t : ℂ) * w)) + (w.im * t) • (fderiv ℝ ωy ((t : ℂ) * w))
  have hg_c : ∀ w ∈ ball z δ, ContinuousOn (g w) (Icc 0 1) := fun w hw => by
    have hp : Continuous (fun t : ℝ => (t : ℂ) * w) := Complex.continuous_ofReal.mul continuous_const
    exact (continuousOn_const.mul (hωx.continuousOn.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb w hw t ht))).add
      (continuousOn_const.mul (hωy.continuousOn.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb w hw t ht)))
  have hg'_c : ContinuousOn (g' z) (Icc 0 1) := by
    have hp : Continuous (fun t : ℝ => (t : ℂ) * z) := Complex.continuous_ofReal.mul continuous_const
    have h0 : z ∈ ball z δ := mem_ball_self hδ_pos
    exact ((((hωx.continuousOn.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb z h0 t ht)).smul continuousOn_const).add
      ((hωy.continuousOn.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb z h0 t ht)).smul continuousOn_const)).add
      ((continuousOn_const.mul continuousOn_id).smul (hf_dx_c.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb z h0 t ht)))).add
      ((continuousOn_const.mul continuousOn_id).smul (hf_dy_c.comp hp.continuousOn fun t ht => hcb_sub (hmem_cb z h0 t ht)))
  have hfin_u : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; simp⟩
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball z δ) (ball_mem_nhds z hδ_pos) (F := g) (F' := g') (bound := fun _ => B)
    (μ := volume.restrict (uIoc (0 : ℝ) 1))
    (Filter.eventually_of_mem (ball_mem_nhds z hδ_pos) fun w hw => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ((hg_c w hw).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ((hg_c z (mem_ball_self hδ_pos)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    (by rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact (hg'_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_uIoc).mono fun t ht w hw => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hwm := hmem_cb w hw t ⟨ht.1.le, ht.2⟩
      have hre_n : ‖Complex.reCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simpa using Complex.abs_re_le_norm v
      have him_n : ‖Complex.imCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simpa using Complex.abs_im_le_norm v
      have hwn : ‖w‖ ≤ R := by
        have hw' : ‖w - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
          _ ≤ R := by dsimp only [δ] at hw'; linarith
      have h1 : ‖ωx ((t : ℂ) * w) • Complex.reCLM‖ ≤ max Mx0 0 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hre_n).trans
          ((by simpa [Real.norm_eq_abs] using hMx0 _ hwm : |ωx ((t : ℂ) * w)| ≤ Mx0).trans (le_max_left _ _))
      have h2 : ‖ωy ((t : ℂ) * w) • Complex.imCLM‖ ≤ max My0 0 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) him_n).trans
          ((by simpa [Real.norm_eq_abs] using hMy0 _ hwm : |ωy ((t : ℂ) * w)| ≤ My0).trans (le_max_left _ _))
      have h3 : ‖(w.re * t) • fderiv ℝ ωx ((t : ℂ) * w)‖ ≤ R * max Mx1 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
        exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) ht.2).trans ((Complex.abs_re_le_norm w).trans hwn))
          ((hMx1 _ hwm).trans (le_max_left _ _)) (norm_nonneg _) (by linarith [norm_nonneg z])
      have h4 : ‖(w.im * t) • fderiv ℝ ωy ((t : ℂ) * w)‖ ≤ R * max My1 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
        exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) ht.2).trans ((Complex.abs_im_le_norm w).trans hwn))
          ((hMy1 _ hwm).trans (le_max_left _ _)) (norm_nonneg _) (by linarith [norm_nonneg z])
      calc ‖g' w t‖ ≤ ‖ωx ((t : ℂ) * w) • Complex.reCLM + ωy ((t : ℂ) * w) • Complex.imCLM + (w.re * t) • fderiv ℝ ωx ((t : ℂ) * w)‖ +
              ‖(w.im * t) • fderiv ℝ ωy ((t : ℂ) * w)‖ := norm_add_le _ _
        _ ≤ (‖ωx ((t : ℂ) * w) • Complex.reCLM‖ + ‖ωy ((t : ℂ) * w) • Complex.imCLM‖ +
              ‖(w.re * t) • fderiv ℝ ωx ((t : ℂ) * w)‖) + ‖(w.im * t) • fderiv ℝ ωy ((t : ℂ) * w)‖ :=
              by linarith [norm_add_le (ωx ((t : ℂ) * w) • Complex.reCLM + ωy ((t : ℂ) * w) • Complex.imCLM) ((w.re * t) • fderiv ℝ ωx ((t : ℂ) * w)),
                           norm_add_le (ωx ((t : ℂ) * w) • Complex.reCLM) (ωy ((t : ℂ) * w) • Complex.imCLM)]
        _ ≤ B := by dsimp only [B]; linarith)
    (integrable_const B)
    ((ae_restrict_mem measurableSet_uIoc).mono fun t ht w hw => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpt := hcb_sub (hmem_cb w hw t ⟨ht.1.le, ht.2⟩)
      have hmul : HasFDerivAt (fun v : ℂ => (t : ℂ) * v) (t • ContinuousLinearMap.id ℝ ℂ) w :=
        (ContinuousLinearMap.mul ℝ ℂ (t : ℂ)).hasFDerivAt.congr_fderiv (by ext v; simp [Complex.real_smul])
      have hfx : HasFDerivAt (fun v : ℂ => ωx ((t : ℂ) * v)) (t • fderiv ℝ ωx ((t : ℂ) * w)) w :=
        ((hωx_da _ hpt).hasFDerivAt.comp w hmul).congr_fderiv (by ext v; simp)
      have hfy : HasFDerivAt (fun v : ℂ => ωy ((t : ℂ) * v)) (t • fderiv ℝ ωy ((t : ℂ) * w)) w :=
        ((hωy_da _ hpt).hasFDerivAt.comp w hmul).congr_fderiv (by ext v; simp)
      exact ((Complex.reCLM.hasFDerivAt.mul hfx).add (Complex.imCLM.hasFDerivAt.mul hfy)).congr_fderiv
        (by ext v; dsimp only [g']; simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring))
  have hfn_eq : (fun w => ∫ t in (0 : ℝ)..1, (w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w))) =
      fun w => ∫ t in uIoc (0 : ℝ) 1, g w t := by
    funext w; rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [hfn_eq]
  refine hres.congr_fderiv ?_
  ext v
  have hdecomp : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have hint_g' : Integrable (g' z) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hg'_c.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [ContinuousLinearMap.integral_apply hint_g' v,
      show (ωx z • Complex.reCLM + ωy z • Complex.imCLM) v = v.re * ωx z + v.im * ωy z by
        simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring]
  have hftc_x : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s * ωx ((s : ℂ) * z)) ((g' z t) 1) t := fun t ht => by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hw : (t : ℂ) * z ∈ unitDisk := by
      rw [unitDisk, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz_lt
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have : (fun h : ℝ => ((t + h : ℝ) : ℂ) * z - (t : ℂ) * z - h • z) = fun _ => 0 := by
        funext h; rw [Complex.real_smul]; push_cast; ring
      rw [this]; exact Asymptotics.isLittleO_zero _ _
    have hdz : (fderiv ℝ ωx ((t : ℂ) * z)) z = z.re * dx ωx ((t : ℂ) * z) + z.im * dy ωx ((t : ℂ) * z) := by
      have hze : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
      calc (fderiv ℝ ωx ((t : ℂ) * z)) z = (fderiv ℝ ωx ((t : ℂ) * z)) (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg _ hze
        _ = z.re * dx ωx ((t : ℂ) * z) + z.im * dy ωx ((t : ℂ) * z) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                ← dx_eq_fderiv (hωx_da _ hw), ← dy_eq_fderiv (hωx_da _ hw)]
    refine ((hasDerivAt_id t).mul ((hωx_da _ hw).hasFDerivAt.comp_hasDerivAt t hlin)).congr_deriv ?_
    dsimp only [g']; simp only [add_apply, smul_apply, smul_eq_mul,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, one_mul]
    rw [← dx_eq_fderiv (hωx_da _ hw), ← dx_eq_fderiv (hωy_da _ hw), hcurl _ hw, hdz]
    simp only [Function.comp_apply, id_eq]; ring
  have hftc_y : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s * ωy ((s : ℂ) * z)) ((g' z t) Complex.I) t := fun t ht => by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hw : (t : ℂ) * z ∈ unitDisk := by
      rw [unitDisk, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz_lt
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have : (fun h : ℝ => ((t + h : ℝ) : ℂ) * z - (t : ℂ) * z - h • z) = fun _ => 0 := by
        funext h; rw [Complex.real_smul]; push_cast; ring
      rw [this]; exact Asymptotics.isLittleO_zero _ _
    have hdz : (fderiv ℝ ωy ((t : ℂ) * z)) z = z.re * dx ωy ((t : ℂ) * z) + z.im * dy ωy ((t : ℂ) * z) := by
      have hze : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
      calc (fderiv ℝ ωy ((t : ℂ) * z)) z = (fderiv ℝ ωy ((t : ℂ) * z)) (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg _ hze
        _ = z.re * dx ωy ((t : ℂ) * z) + z.im * dy ωy ((t : ℂ) * z) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                ← dx_eq_fderiv (hωy_da _ hw), ← dy_eq_fderiv (hωy_da _ hw)]
    refine ((hasDerivAt_id t).mul ((hωy_da _ hw).hasFDerivAt.comp_hasDerivAt t hlin)).congr_deriv ?_
    dsimp only [g']; simp only [add_apply, smul_apply, smul_eq_mul,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, one_mul]
    rw [← dy_eq_fderiv (hωx_da _ hw), ← dy_eq_fderiv (hωy_da _ hw), ← hcurl _ hw, hdz]
    simp only [Function.comp_apply, id_eq]; ring
  have h1c : ContinuousOn (fun t : ℝ => (g' z t) 1) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hg'_c
  have hIc : ContinuousOn (fun t : ℝ => (g' z t) Complex.I) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hg'_c
  have hix : ∫ t in uIoc (0 : ℝ) 1, (g' z t) 1 = ωx z := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_x (h1c.intervalIntegrable_of_Icc (by norm_num))
  have hiy : ∫ t in uIoc (0 : ℝ) 1, (g' z t) Complex.I = ωy z := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_y (hIc.intervalIntegrable_of_Icc (by norm_num))
  have hlin_pt : (fun t : ℝ => (g' z t) v) = fun t => v.re * (g' z t) 1 + v.im * (g' z t) Complex.I := by
    funext t; conv_lhs => rw [hdecomp]; simp only [map_add, map_smul, smul_eq_mul]
  have hu_sub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact Ioc_subset_Icc_self
  rw [hlin_pt, integral_add
    (((h1c.integrableOn_compact isCompact_Icc).mono_set hu_sub).const_mul v.re)
    (((hIc.integrableOn_compact isCompact_Icc).mono_set hu_sub).const_mul v.im),
    integral_const_mul, integral_const_mul, hix, hiy]

/-- Interpolation bound for |B - h| given |∇B| ≤ L, B = h on ∂Ω, and ‖B - h‖_{L^2} ≤ h. -/
lemma abs_magB_sub_le {K h L : ℝ} {U : Field} (hmin : minimF K h U)
    (hh : 0 < h) (hL_pos : 0 < L)
    (hgrad : ∀ w ∈ unitDisk, Real.sqrt (dx (magB U) w ^ 2 + dy (magB U) w ^ 2) ≤ L) :
    ∀ w₀ ∈ closure unitDisk, |magB U w₀ - h| ≤ max (3 * h) (3 * Real.sqrt L * Real.sqrt h) := by
  have hB_cd := contDiff_magB hmin.1
  have hE : glE K h U ≤ h ^ 2 / 2 := minim_energy_le hmin
  have hEB : ∫ w in unitDisk, (magB U w - h) ^ 2 ≤ h ^ 2 := by
    have h1 : ∫ w in unitDisk, (magB U w - h) ^ 2 / 2 ≤ glE K h U := by
      refine setIntegral_mono_on
        (hint_unitDisk_of_cont (((hB_cd.continuous.sub continuous_const).pow 2).div_const 2))
        (hint_unitDisk_of_cont (by
          unfold glG
          exact ((((cont_covX hmin.1).norm.pow 2).add ((cont_covY hmin.1).norm.pow 2)).add
            ((hB_cd.continuous.sub continuous_const).pow 2)).add
            ((continuous_const.mul ((continuous_const.sub (hmin.1.1.continuous.norm.pow 2)).pow 2)).div_const 4) |>.div_const 2))
        unitDisk_isOpen.measurableSet fun w _ => by
          unfold glG; linarith [sq_nonneg ‖covX U w‖, sq_nonneg ‖covY U w‖,
            show 0 ≤ K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 4 by positivity]
    rw [integral_div] at h1; linarith
  intro w₀ hw₀
  set M_B := |magB U w₀ - h|
  by_cases hMB0 : M_B = 0
  · rw [hMB0]; positivity
  have hMB_pos : 0 < M_B := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hMB0)
  set r := min 1 (M_B / (2 * L))
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hlip : ∀ w ∈ unitDisk ∩ ball w₀ r, M_B / 2 ≤ |magB U w - h| := fun w hw => by
    have hwd : ‖w - w₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hw.2
    have hdiff : |magB U w - magB U w₀| ≤ L * ‖w - w₀‖ := by
      set d := w - w₀
      have hhd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => magB U (w₀ + (t : ℂ) * d))
          (d.re * dx (magB U) (w₀ + (s : ℂ) * d) + d.im * dy (magB U) (w₀ + (s : ℂ) * d)) s :=
        fun s _ => by
          have hd := (hB_cd.differentiable (by norm_num)).differentiableAt (x := w₀ + (s : ℂ) * d)
          have hlin : HasDerivAt (fun t : ℝ => w₀ + (t : ℂ) * d) d s := by
            rw [hasDerivAt_iff_isLittleO_nhds_zero]
            have : (fun t : ℝ => w₀ + ((s + t : ℝ) : ℂ) * d - (w₀ + (s : ℂ) * d) - t • d) = fun _ => 0 := by
              funext t; rw [Complex.real_smul]; push_cast; ring
            rw [this]; exact Asymptotics.isLittleO_zero _ _
          refine (hd.hasFDerivAt.comp_hasDerivAt s hlin).congr_deriv ?_
          have hdec : d = d.re • (1 : ℂ) + d.im • Complex.I := by apply Complex.ext <;> simp
          calc (fderiv ℝ (magB U) (w₀ + (s : ℂ) * d)) d
              = (fderiv ℝ (magB U) (w₀ + (s : ℂ) * d)) (d.re • (1 : ℂ) + d.im • Complex.I) := congrArg _ hdec
            _ = d.re * dx (magB U) (w₀ + (s : ℂ) * d) + d.im * dy (magB U) (w₀ + (s : ℂ) * d) := by
                rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                    ← dx_eq_fderiv hd, ← dy_eq_fderiv hd]
      have hpc : Continuous (fun s : ℝ => w₀ + (s : ℂ) * d) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hc : Continuous (fun s : ℝ => d.re * dx (magB U) (w₀ + (s : ℂ) * d) + d.im * dy (magB U) (w₀ + (s : ℂ) * d)) :=
        (continuous_const.mul ((cont_dx_of_contDiff hB_cd).comp hpc)).add
          (continuous_const.mul ((cont_dy_of_contDiff hB_cd).comp hpc))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hc.intervalIntegrable _ _)
      have hval : magB U w - magB U w₀ = ∫ s in (0 : ℝ)..1,
          (d.re * dx (magB U) (w₀ + (s : ℂ) * d) + d.im * dy (magB U) (w₀ + (s : ℂ) * d)) := by
        simpa [d] using hftc.symm
      rw [hval, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
      refine (intervalIntegral.integral_mono_on (by norm_num) (hc.norm.intervalIntegrable _ _)
        (intervalIntegrable_const (c := L * ‖d‖)) fun s hs => ?_).trans_eq (by simp)
      have hmem_cl : w₀ + (s : ℂ) * d ∈ closure unitDisk := by
        rw [unitDisk_closure, mem_closedBall_zero_iff]
        have h1 : ‖w₀‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hw₀
        have h2 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw.1
        rw [show w₀ + (s : ℂ) * d = ((1 - s : ℝ) : ℂ) * w₀ + (s : ℂ) * w by dsimp only [d]; push_cast; ring]
        calc ‖((1 - s : ℝ) : ℂ) * w₀ + (s : ℂ) * w‖
            ≤ ‖((1 - s : ℝ) : ℂ) * w₀‖ + ‖(s : ℂ) * w‖ := norm_add_le _ _
          _ = (1 - s) * ‖w₀‖ + s * ‖w‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
          _ ≤ (1 - s) * 1 + s * 1 := by nlinarith [hs.1, hs.2]
          _ = 1 := by ring
      have hgs : Real.sqrt (dx (magB U) (w₀ + (s : ℂ) * d) ^ 2 + dy (magB U) (w₀ + (s : ℂ) * d) ^ 2) ≤ L := by
        have hcl : IsClosed {z ∈ closure unitDisk | Real.sqrt (dx (magB U) z ^ 2 + dy (magB U) z ^ 2) ≤ L} :=
          isClosed_closure.inter (isClosed_le
            (Real.continuous_sqrt.comp (((cont_dx_of_contDiff hB_cd).pow 2).add ((cont_dy_of_contDiff hB_cd).pow 2)))
            continuous_const)
        exact (hcl.closure_subset_iff.2 (fun z hz => ⟨subset_closure hz, hgrad z hz⟩) hmem_cl).2
      have hcs : (d.re * dx (magB U) (w₀ + (s : ℂ) * d) + d.im * dy (magB U) (w₀ + (s : ℂ) * d)) ^ 2 ≤
          ‖d‖ ^ 2 * (dx (magB U) (w₀ + (s : ℂ) * d) ^ 2 + dy (magB U) (w₀ + (s : ℂ) * d) ^ 2) := by
        rw [norm_sq_eq_re_im]
        nlinarith [sq_nonneg (d.re * dy (magB U) (w₀ + (s : ℂ) * d) - d.im * dx (magB U) (w₀ + (s : ℂ) * d))]
      have hsq : (dx (magB U) (w₀ + (s : ℂ) * d) ^ 2 + dy (magB U) (w₀ + (s : ℂ) * d) ^ 2) ≤ L ^ 2 := by
        have hsr := Real.sq_sqrt (by positivity : 0 ≤ dx (magB U) (w₀ + (s : ℂ) * d) ^ 2 + dy (magB U) (w₀ + (s : ℂ) * d) ^ 2)
        nlinarith [hgs, Real.sqrt_nonneg (dx (magB U) (w₀ + (s : ℂ) * d) ^ 2 + dy (magB U) (w₀ + (s : ℂ) * d) ^ 2), hL_pos]
      rw [Real.norm_eq_abs]
      have hab2 : (d.re * dx (magB U) (w₀ + (s : ℂ) * d) + d.im * dy (magB U) (w₀ + (s : ℂ) * d)) ^ 2 ≤ (L * ‖d‖) ^ 2 :=
        hcs.trans (by nlinarith [sq_nonneg ‖d‖, hsq])
      nlinarith [sq_abs (d.re * dx (magB U) (w₀ + (s : ℂ) * d) + d.im * dy (magB U) (w₀ + (s : ℂ) * d)),
        abs_nonneg (d.re * dx (magB U) (w₀ + (s : ℂ) * d) + d.im * dy (magB U) (w₀ + (s : ℂ) * d)),
        mul_nonneg hL_pos.le (norm_nonneg d)]
    have hLr : L * ‖w - w₀‖ ≤ M_B / 2 := by
      have : r ≤ M_B / (2 * L) := min_le_right _ _
      calc L * ‖w - w₀‖ ≤ L * r := by gcongr
        _ ≤ L * (M_B / (2 * L)) := by gcongr
        _ = M_B / 2 := by field_simp [hL_pos.ne']
    have htri : |magB U w₀ - h| ≤ |magB U w - h| + |magB U w - magB U w₀| := by
      have := abs_sub (magB U w - h) (magB U w - magB U w₀)
      simpa [show magB U w - h - (magB U w - magB U w₀) = magB U w₀ - h by ring] using this
    linarith
  obtain ⟨c, hc_sub⟩ := exists_subball_unitDisk hw₀ hr0 hr1
  have hfin_c : IsFiniteMeasure (volume.restrict (ball c (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall c (r / 2)).measure_lt_top⟩
  have hlow : (M_B ^ 2 / 4) * (Real.pi * (r / 2) ^ 2) ≤ h ^ 2 := by
    have h1 := setIntegral_mono_on (integrable_const (M_B ^ 2 / 4))
      ((hint_unitDisk_of_cont ((hB_cd.continuous.sub continuous_const).pow 2)).mono_set (hc_sub.trans inter_subset_left))
      measurableSet_ball fun w hw => by
        have hmb := hlip w (hc_sub hw)
        dsimp only [Pi.pow_apply, Pi.sub_apply]
        calc M_B ^ 2 / 4 = (M_B / 2) ^ 2 := by ring
          _ ≤ |magB U w - h| ^ 2 := pow_le_pow_left₀ (by positivity) hmb 2
          _ = (magB U w - h) ^ 2 := sq_abs _
    have h2 := setIntegral_mono_set
      (hint_unitDisk_of_cont (f := fun w => (magB U w - h) ^ 2) ((hB_cd.continuous.sub continuous_const).pow 2))
      (ae_of_all _ fun w => sq_nonneg (magB U w - h)) (ae_of_all _ fun _ hw => (hc_sub hw).1)
    rw [setIntegral_const, smul_eq_mul, mul_comm, volume_real_ball c (by positivity : 0 ≤ r / 2)] at h1
    dsimp only [Pi.pow_apply, Pi.sub_apply] at h1
    linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases hcase : r = 1
  · rw [hcase] at hlow
    have : M_B ^ 2 ≤ (3 * h) ^ 2 := by nlinarith
    have hMB3 : M_B ≤ 3 * h := by nlinarith
    exact hMB3.trans (le_max_left _ _)
  · have hr_eq : r = M_B / (2 * L) := (min_eq_right (le_of_not_gt fun hgt => hcase (min_eq_left hgt.le)))
    rw [hr_eq] at hlow
    have : M_B ^ 4 ≤ (3 * Real.sqrt L * Real.sqrt h) ^ 4 := by
      have hsq : (3 * Real.sqrt L * Real.sqrt h) ^ 4 = 81 * L ^ 2 * h ^ 2 := by
        calc (3 * Real.sqrt L * Real.sqrt h) ^ 4
            = 81 * (Real.sqrt L ^ 2) ^ 2 * (Real.sqrt h ^ 2) ^ 2 := by ring
          _ = 81 * L ^ 2 * h ^ 2 := by rw [Real.sq_sqrt hL_pos.le, Real.sq_sqrt hh.le]
      rw [hsq]
      have hsimp : M_B ^ 2 / 4 * (Real.pi * (M_B / (2 * L) / 2) ^ 2) = Real.pi * M_B ^ 4 / (64 * L ^ 2) := by
        field_simp [hL_pos.ne']; ring
      rw [hsimp] at hlow
      have hmul : Real.pi * M_B ^ 4 ≤ 64 * L ^ 2 * h ^ 2 := by
        have := (div_le_iff₀ (by positivity : 0 < 64 * L ^ 2)).1 hlow; linarith
      have h3m : 3 * M_B ^ 4 ≤ Real.pi * M_B ^ 4 :=
        mul_le_mul_of_nonneg_right hpi.le (by positivity)
      linarith [mul_nonneg (sq_nonneg L) (sq_nonneg h)]
    have hle : M_B ≤ 3 * Real.sqrt L * Real.sqrt h := by
      by_contra hgt; push Not at hgt
      have h1 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
      linarith
    exact hle.trans (le_max_right _ _)


end SingleWellRefute
