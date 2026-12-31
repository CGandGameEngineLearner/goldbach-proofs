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
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.ClearingOutBase

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

private lemma greenA_sup_bound {K h L : ℝ} {B : ℂ → ℝ}
    (hK : (10 : ℝ) ^ 16 ≤ K) (hh : 0 < h) (hhK : h ^ 4 ≤ K)
    (hL_gt : 1000 * K < L) (hh_le_L : h ≤ L)
    (hB_cd : ContDiff ℝ ⊤ B)
    (hB_sup : ∀ w ∈ closure unitDisk, |B w| ≤ 4 * Real.sqrt L * Real.sqrt h)
    (hB_l2 : ∫ w in unitDisk, B w ^ 2 ≤ 9 * h ^ 2) :
    ∀ z ∈ closure unitDisk, Real.sqrt (greenAx B z ^ 2 + greenAy B z ^ 2) ≤ (1 : ℝ) / 10 ^ 6 * L := by
  have hL_pos : 0 < L := by linarith
  intro z hz
  have h1 := greenA_norm_le hB_cd.continuous.continuousOn hz
  set δ := 1 / L
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := (div_lt_one hL_pos).2 (by linarith)
  have hfin_in : IsFiniteMeasure (volume.restrict (unitDisk ∩ ball z δ)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (inter_subset_left.trans subset_closure))
          unitDisk_isCompact_closure.measure_lt_top⟩
  have hsubD : unitDisk ⊆ ball z 2 := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    have hw1 : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
    have hz1 : ‖z‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz
    calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le _ _
      _ < 2 := by linarith
  have hint_all : IntegrableOn (fun w => ‖z - w‖⁻¹ * |B w|) unitDisk volume := by
    obtain ⟨M, hM⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hB_cd.continuous.continuousOn
    have hdom := ((integral_inv_norm_ball z (by norm_num : (0 : ℝ) ≤ 2)).1.mono_set hsubD).mul_const (max 0 M)
    refine hdom.mono'
      (((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable.mul
        hB_cd.continuous.norm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem unitDisk_isOpen.measurableSet] with w hw
    rw [Real.norm_of_nonneg (by positivity), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left
      ((by simpa [Real.norm_eq_abs] using hM w (subset_closure hw) : |B w| ≤ M).trans (le_max_right _ _))
      (by positivity)
  have hsplit : ∫ w in unitDisk, ‖z - w‖⁻¹ * |B w| =
      (∫ w in unitDisk ∩ ball z δ, ‖z - w‖⁻¹ * |B w|) +
      (∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ * |B w|) := by
    rw [← setIntegral_union disjoint_inf_sdiff (unitDisk_isOpen.measurableSet.diff measurableSet_ball)
          (hint_all.mono_set inter_subset_left) (hint_all.mono_set sdiff_subset),
        inter_union_sdiff]
  have hI_in : ∫ w in unitDisk ∩ ball z δ, ‖z - w‖⁻¹ * |B w| ≤ 8 * Real.pi * Real.sqrt h / Real.sqrt L := by
    have hle_e : ∫⁻ w in unitDisk ∩ ball z δ, ENNReal.ofReal (‖z - w‖⁻¹ * |B w|) ≤
        ENNReal.ofReal (4 * Real.sqrt L * Real.sqrt h * (2 * Real.pi * δ)) := by
      calc ∫⁻ w in unitDisk ∩ ball z δ, ENNReal.ofReal (‖z - w‖⁻¹ * |B w|)
          ≤ ∫⁻ w in unitDisk ∩ ball z δ, ENNReal.ofReal (4 * Real.sqrt L * Real.sqrt h) * ENNReal.ofReal ‖w - z‖⁻¹ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem (unitDisk_isOpen.measurableSet.inter measurableSet_ball)] with w ⟨hwD, _⟩
              rw [norm_sub_rev z w, ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB_sup w (subset_closure hwD)) (by positivity))
        _ ≤ ∫⁻ w in ball z δ, ENNReal.ofReal (4 * Real.sqrt L * Real.sqrt h) * ENNReal.ofReal ‖w - z‖⁻¹ :=
              lintegral_mono_set inter_subset_right
        _ = ENNReal.ofReal (4 * Real.sqrt L * Real.sqrt h) * ENNReal.ofReal (2 * Real.pi * δ) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_norm_ball z hδ0.le]
        _ = ENNReal.ofReal (4 * Real.sqrt L * Real.sqrt h * (2 * Real.pi * δ)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
          (hint_all.mono_set inter_subset_left).aestronglyMeasurable]
    have h1' := (ENNReal.toReal_le_of_le_ofReal (by positivity) hle_e)
    refine h1'.trans_eq ?_
    dsimp only [δ]; field_simp [hL_pos.ne', (Real.sqrt_pos.2 hL_pos).ne']
    rw [Real.sq_sqrt hL_pos.le]; ring
  have hI_out : ∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ * |B w| ≤ 15 * h * Real.sqrt (Real.sqrt L) := by
    have hinv2_e : ∫⁻ w in ball z 2 \ ball z δ, ENNReal.ofReal (‖w - z‖⁻¹ ^ 2) ≤
        ENNReal.ofReal (2 * Real.pi * Real.log (2 * L)) := by
      have hrad := lintegral_annulus_radial z hδ0.le (by linarith : δ ≤ 2)
        (g := fun t => ENNReal.ofReal (t⁻¹ ^ 2)) (by fun_prop)
      rw [hrad]
      have hr_int : ∫⁻ t in Ioo δ 2, ENNReal.ofReal t * ENNReal.ofReal (t⁻¹ ^ 2) =
          ENNReal.ofReal (Real.log (2 * L)) := by
        have hrew : ∫⁻ t in Ioo δ 2, ENNReal.ofReal t * ENNReal.ofReal (t⁻¹ ^ 2) =
            ∫⁻ t in Ioo δ 2, ENNReal.ofReal t⁻¹ :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
            have htp : 0 < t := lt_trans hδ0 ht.1
            rw [← ENNReal.ofReal_mul htp.le]; congr 1; field_simp [htp.ne']
        rw [hrew]
        have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc δ 2) := fun t ht =>
          (continuousAt_id.inv₀ (by linarith [ht.1] : t ≠ 0)).continuousWithinAt
        have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo δ 2) volume :=
          (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hi
              (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht => inv_nonneg.2 (by linarith [ht.1])),
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : δ ≤ 2),
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log)
              (fun t ht => Real.hasDerivAt_log (by
                have := (uIcc_of_le (by linarith : δ ≤ 2) ▸ ht).1; linarith))
              (hc.intervalIntegrable_of_Icc (by linarith))]
        congr 1; rw [← Real.log_div (by norm_num) hδ0.ne']; dsimp only [δ]; field_simp [hL_pos.ne']
      rw [hr_int, ← ENNReal.ofReal_mul (by positivity)]
    have hinv2_int : IntegrableOn (fun w => ‖z - w‖⁻¹ ^ 2) (unitDisk \ ball z δ) volume ∧
        ∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ ^ 2 ≤ 2 * Real.pi * Real.log (2 * L) := by
      have hsub : unitDisk \ ball z δ ⊆ ball z 2 \ ball z δ := sdiff_subset_sdiff_left hsubD
      have hle := (lintegral_mono_set hsub).trans hinv2_e
      have hm : AEStronglyMeasurable (fun w => ‖z - w‖⁻¹ ^ 2) (volume.restrict (unitDisk \ ball z δ)) :=
        ((continuous_const.sub continuous_id).norm.measurable.inv.pow_const 2).aestronglyMeasurable
      have hle' : ∫⁻ w in unitDisk \ ball z δ, ENNReal.ofReal (‖z - w‖⁻¹ ^ 2) ≤
          ENNReal.ofReal (2 * Real.pi * Real.log (2 * L)) :=
        (lintegral_congr fun w => by rw [norm_sub_rev z w]).trans_le hle
      refine ⟨⟨hm, ?_⟩, ?_⟩
      · rw [hasFiniteIntegral_iff_eNorm]
        exact lt_of_le_of_lt ((lintegral_congr fun w => by
          rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]).trans_le hle')
          ENNReal.ofReal_lt_top
      · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity) hm]
        exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hle'
    have hcs : (∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ * |B w|) ^ 2 ≤
        (∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ ^ 2) * (∫ w in unitDisk \ ball z δ, B w ^ 2) := by
      set A := ∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ ^ 2
      set C := ∫ w in unitDisk \ ball z δ, B w ^ 2
      set I := ∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ * |B w|
      have hiB : IntegrableOn (fun w => B w ^ 2) (unitDisk \ ball z δ) volume :=
        (hint_unitDisk_of_cont (hB_cd.continuous.pow 2)).mono_set sdiff_subset
      have hiAB : IntegrableOn (fun w => ‖z - w‖⁻¹ * |B w|) (unitDisk \ ball z δ) volume :=
        hint_all.mono_set sdiff_subset
      have hnn : ∀ t : ℝ, 0 ≤ A - 2 * t * I + t ^ 2 * C := fun t => by
        have h0 : 0 ≤ ∫ w in unitDisk \ ball z δ, (‖z - w‖⁻¹ - t * |B w|) ^ 2 :=
          setIntegral_nonneg (unitDisk_isOpen.measurableSet.diff measurableSet_ball) fun _ _ => sq_nonneg _
        have hexp : ∫ w in unitDisk \ ball z δ, (‖z - w‖⁻¹ - t * |B w|) ^ 2 =
            A - 2 * t * I + t ^ 2 * C := by
          have hsub_i : IntegrableOn (fun w => ‖z - w‖⁻¹ ^ 2 - 2 * t * (‖z - w‖⁻¹ * |B w|))
              (unitDisk \ ball z δ) volume := hinv2_int.1.sub (hiAB.const_mul (2 * t))
          have hmul_i : IntegrableOn (fun w => t ^ 2 * B w ^ 2) (unitDisk \ ball z δ) volume :=
            hiB.const_mul (t ^ 2)
          rw [show (fun w => (‖z - w‖⁻¹ - t * |B w|) ^ 2) =
                fun w => ‖z - w‖⁻¹ ^ 2 - 2 * t * (‖z - w‖⁻¹ * |B w|) + t ^ 2 * B w ^ 2 from
              funext fun w => by rw [sub_sq, mul_pow, sq_abs]; ring,
              integral_add (f := fun w => ‖z - w‖⁻¹ ^ 2 - 2 * t * (‖z - w‖⁻¹ * |B w|))
                (g := fun w => t ^ 2 * B w ^ 2) hsub_i hmul_i,
              integral_sub (f := fun w => ‖z - w‖⁻¹ ^ 2) (g := fun w => 2 * t * (‖z - w‖⁻¹ * |B w|))
                hinv2_int.1 (hiAB.const_mul (2 * t)),
              integral_const_mul (2 * t) (fun w => ‖z - w‖⁻¹ * |B w|),
              integral_const_mul (t ^ 2) (fun w => B w ^ 2)]
        linarith
      have hC_nn : 0 ≤ C := setIntegral_nonneg (unitDisk_isOpen.measurableSet.diff measurableSet_ball) fun _ _ => sq_nonneg _
      have hA_nn : 0 ≤ A := setIntegral_nonneg (unitDisk_isOpen.measurableSet.diff measurableSet_ball) fun _ _ => sq_nonneg _
      by_cases hC0 : C = 0
      · have h1 : ∀ t : ℝ, 0 ≤ A - 2 * t * I := fun t => by have := hnn t; rw [hC0] at this; linarith
        have hI0 : I = 0 := by
          by_contra hne
          have := h1 ((A + 1) / (2 * I))
          have h2 : 2 * ((A + 1) / (2 * I)) * I = A + 1 := by field_simp [hne]
          linarith
        rw [hI0, hC0]; norm_num
      · have hCp : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
        have := hnn (I / C)
        have hmul : C * (A - 2 * (I / C) * I + (I / C) ^ 2 * C) = A * C - I ^ 2 := by field_simp [hCp.ne']; ring
        nlinarith
    have hB_sdiff : ∫ w in unitDisk \ ball z δ, B w ^ 2 ≤ 9 * h ^ 2 :=
      (setIntegral_mono_set (hint_unitDisk_of_cont (hB_cd.continuous.pow 2))
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hw => sdiff_subset hw)).trans hB_l2
    have hlog_bd : Real.log (2 * L) ≤ 3 * Real.sqrt L := by
      have h1 := log_le_two_sqrt (by linarith : 0 < 2 * L)
      have h2 : 2 * Real.sqrt (2 * L) ≤ 3 * Real.sqrt L := by
        have hs2 : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
        have : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
        rw [hs2]; nlinarith [Real.sqrt_nonneg L]
      linarith
    have hsq_bd : (∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ * |B w|) ^ 2 ≤ (15 * h * Real.sqrt (Real.sqrt L)) ^ 2 := by
      have h1 : (15 * h * Real.sqrt (Real.sqrt L)) ^ 2 = 225 * h ^ 2 * Real.sqrt L := by
        calc (15 * h * Real.sqrt (Real.sqrt L)) ^ 2 = 225 * h ^ 2 * Real.sqrt (Real.sqrt L) ^ 2 := by ring
          _ = 225 * h ^ 2 * Real.sqrt L := by rw [Real.sq_sqrt (Real.sqrt_nonneg L)]
      rw [h1]
      have hA_bd : ∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ ^ 2 ≤ 24 * Real.sqrt L := by
        have h2 := hinv2_int.2
        have hlog_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
        nlinarith [Real.pi_lt_four, Real.sqrt_nonneg L, h2, hlog_bd, hlog_nn]
      have hC_nn : 0 ≤ ∫ w in unitDisk \ ball z δ, B w ^ 2 :=
        setIntegral_nonneg (unitDisk_isOpen.measurableSet.diff measurableSet_ball) fun _ _ => sq_nonneg _
      have hA_nn : 0 ≤ ∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ ^ 2 :=
        setIntegral_nonneg (unitDisk_isOpen.measurableSet.diff measurableSet_ball) fun _ _ => sq_nonneg _
      calc (∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ * |B w|) ^ 2
          ≤ (∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ ^ 2) * (∫ w in unitDisk \ ball z δ, B w ^ 2) := hcs
        _ ≤ (24 * Real.sqrt L) * (9 * h ^ 2) := mul_le_mul hA_bd hB_sdiff hC_nn (by positivity)
        _ ≤ 225 * h ^ 2 * Real.sqrt L := by nlinarith [sq_nonneg h, Real.sqrt_nonneg L]
    nlinarith [setIntegral_nonneg (s := unitDisk \ ball z δ) (μ := volume)
      (unitDisk_isOpen.measurableSet.diff measurableSet_ball)
      (f := fun w => ‖z - w‖⁻¹ * |B w|) fun _ _ => by positivity,
      show 0 ≤ 15 * h * Real.sqrt (Real.sqrt L) by positivity]
  have hL_big : (10 : ℝ) ^ 19 ≤ L := by linarith
  have hterm1 : 8 * Real.sqrt h / Real.sqrt L ≤ (1 : ℝ) / (2 * 10 ^ 6) * L := by
    have : Real.sqrt h ≤ Real.sqrt L := Real.sqrt_le_sqrt hh_le_L
    calc 8 * Real.sqrt h / Real.sqrt L ≤ 8 * Real.sqrt L / Real.sqrt L := by gcongr
      _ = 8 := by field_simp [(Real.sqrt_pos.2 hL_pos).ne']
      _ ≤ (1 : ℝ) / (2 * 10 ^ 6) * L := by linarith
  have hterm2 : 15 / Real.pi * h * Real.sqrt (Real.sqrt L) ≤ (1 : ℝ) / (2 * 10 ^ 6) * L := by
    have hssL_le : h * Real.sqrt (Real.sqrt L) ≤ Real.sqrt L := by
      have h1 : h ^ 4 ≤ L := by linarith
      have h2 : h ^ 2 ≤ Real.sqrt L := by rw [Real.le_sqrt (sq_nonneg h) hL_pos.le]; linarith
      have h3 : h ≤ Real.sqrt (Real.sqrt L) := by rw [Real.le_sqrt hh.le (Real.sqrt_nonneg L)]; exact h2
      calc h * Real.sqrt (Real.sqrt L) ≤ Real.sqrt (Real.sqrt L) * Real.sqrt (Real.sqrt L) := by gcongr
        _ = Real.sqrt L := Real.mul_self_sqrt (Real.sqrt_nonneg L)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h5 : 15 / Real.pi ≤ 5 := (div_le_iff₀ Real.pi_pos).2 (by linarith)
    calc 15 / Real.pi * h * Real.sqrt (Real.sqrt L)
        = (15 / Real.pi) * (h * Real.sqrt (Real.sqrt L)) := by ring
      _ ≤ 5 * Real.sqrt L := by gcongr
      _ ≤ (1 : ℝ) / (2 * 10 ^ 6) * L := by
          have := Real.sq_sqrt hL_pos.le; nlinarith
  calc Real.sqrt (greenAx B z ^ 2 + greenAy B z ^ 2)
      ≤ (1 / Real.pi) * ((∫ w in unitDisk ∩ ball z δ, ‖z - w‖⁻¹ * |B w|) +
          (∫ w in unitDisk \ ball z δ, ‖z - w‖⁻¹ * |B w|)) := by rw [← hsplit]; exact h1
    _ ≤ (1 / Real.pi) * (8 * Real.pi * Real.sqrt h / Real.sqrt L + 15 * h * Real.sqrt (Real.sqrt L)) := by gcongr
    _ = 8 * Real.sqrt h / Real.sqrt L + 15 / Real.pi * h * Real.sqrt (Real.sqrt L) := by
          field_simp [Real.pi_ne_zero]
    _ ≤ (1 : ℝ) / 10 ^ 6 * L := by linarith

private lemma cs_two_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  have hsq : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  exact (Real.le_sqrt (by positivity) (by positivity)).2 hsq

private lemma kelvin_abs_det_fderiv {u : ℂ} (hu : u ≠ 0) :
    HasFDerivAt kelvin (fderiv ℝ kelvin u) u ∧ |(fderiv ℝ kelvin u).det| = ‖u‖⁻¹ ^ 4 := by
  have hkf : HasFDerivAt kelvin (fderiv ℝ kelvin u) u :=
    ((kelvin_contDiffAt hu).differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨hkf, ?_⟩
  have hcw : starRingEnd ℂ u ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2 hu
  have hd1 : fderiv ℝ kelvin u 1 = -(1 / starRingEnd ℂ u ^ 2) := by
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (u + (t : ℂ))) (1 : ℂ) 0 := by
      rw [show (fun t : ℝ => starRingEnd ℂ (u + (t : ℂ))) = fun t : ℝ => starRingEnd ℂ u + (t : ℂ) from
        funext fun t => by simp]
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (starRingEnd ℂ u)
    have hk : HasDerivAt (fun t : ℝ => kelvin (u + (t : ℂ))) (-(1 / starRingEnd ℂ u ^ 2)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).div hc (by simpa using hcw)).congr_deriv (by
        simp [div_eq_mul_inv])
    have hline : HasDerivAt (fun t : ℝ => u + (t : ℂ)) (1 : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add u
    have hkf0 : HasFDerivAt kelvin (fderiv ℝ kelvin u) (u + ((0 : ℝ) : ℂ)) := by simpa using hkf
    have hcmp : HasDerivAt (fun t : ℝ => kelvin (u + (t : ℂ))) (fderiv ℝ kelvin u 1) 0 :=
      (by simpa [Function.comp_def] using hkf0.comp_hasDerivAt (x := (0 : ℝ)) hline :
        HasDerivAt (fun t : ℝ => kelvin (u + (t : ℂ))) (fderiv ℝ kelvin u 1) 0)
    exact hcmp.unique hk
  have hdI : fderiv ℝ kelvin u Complex.I = Complex.I / starRingEnd ℂ u ^ 2 := by
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (u + Complex.I * (t : ℂ))) (-Complex.I) 0 := by
      rw [show (fun t : ℝ => starRingEnd ℂ (u + Complex.I * (t : ℂ))) = fun t : ℝ => starRingEnd ℂ u + (-Complex.I) * (t : ℂ) from
        funext fun t => by simp]
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-Complex.I)).const_add (starRingEnd ℂ u)
    have hk : HasDerivAt (fun t : ℝ => kelvin (u + Complex.I * (t : ℂ))) (Complex.I / starRingEnd ℂ u ^ 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).div hc (by simpa using hcw)).congr_deriv (by
        simp [div_eq_mul_inv])
    have hline : HasDerivAt (fun t : ℝ => u + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add u
    have hkf0 : HasFDerivAt kelvin (fderiv ℝ kelvin u) (u + Complex.I * ((0 : ℝ) : ℂ)) := by simpa using hkf
    have hcmp : HasDerivAt (fun t : ℝ => kelvin (u + Complex.I * (t : ℂ))) (fderiv ℝ kelvin u Complex.I) 0 :=
      (by simpa [Function.comp_def] using hkf0.comp_hasDerivAt (x := (0 : ℝ)) hline :
        HasDerivAt (fun t : ℝ => kelvin (u + Complex.I * (t : ℂ))) (fderiv ℝ kelvin u Complex.I) 0)
    exact hcmp.unique hk
  set a : ℂ := -(1 / starRingEnd ℂ u ^ 2)
  have hdet_eq : (fderiv ℝ kelvin u).det = -(a.re ^ 2 + a.im ^ 2) := by
    have hb : fderiv ℝ kelvin u Complex.I = -Complex.I * a := by rw [hdI]; dsimp only [a]; ring
    have hrep0 : ∀ z : ℂ, Complex.basisOneI.repr z 0 = z.re := fun z => by
      have h := congrArg Complex.re (Complex.basisOneI.sum_repr z)
      simp only [Fin.sum_univ_two, Complex.add_re] at h
      simp [Complex.coe_basisOneI] at h ⊢
    have hrep1 : ∀ z : ℂ, Complex.basisOneI.repr z 1 = z.im := fun z => by
      have h := congrArg Complex.im (Complex.basisOneI.sum_repr z)
      simp only [Fin.sum_univ_two, Complex.add_im] at h
      simp [Complex.coe_basisOneI] at h ⊢
    have hm := LinearMap.det_toMatrix Complex.basisOneI (fderiv ℝ kelvin u).toLinearMap
    change (fderiv ℝ kelvin u).toLinearMap.det = -(a.re ^ 2 + a.im ^ 2)
    rw [← hm, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hrep0, hrep1,
      ContinuousLinearMap.coe_coe, Fin.isValue]
    rw [show Complex.basisOneI 0 = (1 : ℂ) by simp [Complex.coe_basisOneI],
        show Complex.basisOneI 1 = Complex.I by simp [Complex.coe_basisOneI], hd1, hb]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
  rw [hdet_eq, abs_neg, abs_of_nonneg (by positivity), ← norm_sq_eq_re_im]
  dsimp only [a]; rw [norm_neg, one_div, norm_inv, norm_pow, Complex.norm_conj]; ring

private lemma hasDerivAt_line_xC {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun t : ℝ => f (w + (t : ℂ))) (dxC f w) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f w) (w + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero]; exact hf.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => w + (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add w
  have h3 : HasDerivAt (fun t : ℝ => f (w + (t : ℂ))) (fderiv ℝ f w 1) 0 :=
    h1.comp_hasDerivAt (x := (0 : ℝ)) h2
  rwa [← dxC_eq_fderiv hf] at h3

private lemma hasDerivAt_line_yC {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun t : ℝ => f (w + Complex.I * (t : ℂ))) (dyC f w) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f w) (w + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hf.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => w + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add w
  have h3 : HasDerivAt (fun t : ℝ => f (w + Complex.I * (t : ℂ))) (fderiv ℝ f w Complex.I) 0 :=
    h1.comp_hasDerivAt (x := (0 : ℝ)) h2
  rwa [← dyC_eq_fderiv hf] at h3

private lemma hasDerivAt_line_xR {f : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun t : ℝ => f (w + (t : ℂ))) (dx f w) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f w) (w + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero]; exact hf.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => w + (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add w
  have h3 : HasDerivAt (fun t : ℝ => f (w + (t : ℂ))) (fderiv ℝ f w 1) 0 :=
    h1.comp_hasDerivAt (x := (0 : ℝ)) h2
  rwa [← dx_eq_fderiv hf] at h3

private lemma hasDerivAt_line_yR {f : ℂ → ℝ} {w : ℂ} (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun t : ℝ => f (w + Complex.I * (t : ℂ))) (dy f w) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f w) (w + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hf.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => w + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add w
  have h3 : HasDerivAt (fun t : ℝ => f (w + Complex.I * (t : ℂ))) (fderiv ℝ f w Complex.I) 0 :=
    h1.comp_hasDerivAt (x := (0 : ℝ)) h2
  rwa [← dy_eq_fderiv hf] at h3

private lemma gauge_lap_eq {K h : ℝ} {U : Field} {Ax Ay ξ : ℂ → ℝ}
    (hmin : minimF K h U)
    (hAx_cd1 : ContDiffOn ℝ 1 Ax unitDisk) (hAy_cd1 : ContDiffOn ℝ 1 Ay unitDisk)
    (hAc_div : ∀ w ∈ unitDisk, dx Ax w + dy Ay w = 0)
    (hξ_fd : ∀ z ∈ unitDisk, HasFDerivAt ξ ((Ax z - U.2.1 z) • Complex.reCLM + (Ay z - U.2.2 z) • Complex.imCLM) z)
    {w : ℂ} (hw : w ∈ unitDisk) :
    dxC (fun v => (covX U v + Complex.I * (Ax v : ℂ) * U.1 v) * Complex.exp ((ξ v : ℂ) * Complex.I)) w +
    dyC (fun v => (covY U v + Complex.I * (Ay v : ℂ) * U.1 v) * Complex.exp ((ξ v : ℂ) * Complex.I)) w =
      (((K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 w +
        2 * Complex.I * ((Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w) -
        ((Ax w ^ 2 + Ay w ^ 2 : ℝ) : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I) := by
  have hU := hmin.1
  have hXd : DifferentiableAt ℝ (covX U) w := ((contDiff_covX hU).differentiable (by norm_num)).differentiableAt
  have hYd : DifferentiableAt ℝ (covY U) w := ((contDiff_covY hU).differentiable (by norm_num)).differentiableAt
  have hUd : DifferentiableAt ℝ U.1 w := (hU.1.differentiable (by simp)).differentiableAt
  have hAxd : DifferentiableAt ℝ Ax w := (hAx_cd1.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
  have hAyd : DifferentiableAt ℝ Ay w := (hAy_cd1.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
  have hξd := (hξ_fd w hw).differentiableAt
  have hdx_ξ : dx ξ w = Ax w - U.2.1 w := by rw [dx_eq_fderiv hξd, (hξ_fd w hw).fderiv]; simp
  have hdy_ξ : dy ξ w = Ay w - U.2.2 w := by rw [dy_eq_fderiv hξd, (hξ_fd w hw).fderiv]; simp
  have hexp_x : HasDerivAt (fun t : ℝ => Complex.exp ((ξ (w + (t : ℂ)) : ℂ) * Complex.I))
      (Complex.exp ((ξ w : ℂ) * Complex.I) * (((Ax w - U.2.1 w : ℝ) : ℂ) * Complex.I)) 0 :=
    ((Complex.hasDerivAt_exp _).comp 0 ((hasDerivAt_line_xR hξd).ofReal_comp.mul_const Complex.I)).congr_deriv (by simp [hdx_ξ])
  have hexp_y : HasDerivAt (fun t : ℝ => Complex.exp ((ξ (w + Complex.I * (t : ℂ)) : ℂ) * Complex.I))
      (Complex.exp ((ξ w : ℂ) * Complex.I) * (((Ay w - U.2.2 w : ℝ) : ℂ) * Complex.I)) 0 :=
    ((Complex.hasDerivAt_exp _).comp 0 ((hasDerivAt_line_yR hξd).ofReal_comp.mul_const Complex.I)).congr_deriv (by simp [hdy_ξ])
  have hdx_ux : dxC (fun v => (covX U v + Complex.I * (Ax v : ℂ) * U.1 v) * Complex.exp ((ξ v : ℂ) * Complex.I)) w =
      (covXC U (covX U) w + Complex.I * ((dx Ax w : ℝ) : ℂ) * U.1 w +
        2 * Complex.I * (Ax w : ℂ) * covX U w - ((Ax w ^ 2 : ℝ) : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I) := by
    have hpx := ((hasDerivAt_line_xC hXd).add (((hasDerivAt_line_xR hAxd).ofReal_comp.const_mul Complex.I).mul (hasDerivAt_line_xC hUd))).mul hexp_x
    have hd : dxC (fun v => (covX U v + Complex.I * (Ax v : ℂ) * U.1 v) * Complex.exp ((ξ v : ℂ) * Complex.I)) w = _ := hpx.deriv
    rw [hd]; simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_zero, add_zero]
    have hU_dx : dxC U.1 w = covX U w + Complex.I * (U.2.1 w : ℂ) * U.1 w := by unfold covX; dsimp only [dxC]; ring
    unfold covXC; rw [hU_dx]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hdy_uy : dyC (fun v => (covY U v + Complex.I * (Ay v : ℂ) * U.1 v) * Complex.exp ((ξ v : ℂ) * Complex.I)) w =
      (covYC U (covY U) w + Complex.I * ((dy Ay w : ℝ) : ℂ) * U.1 w +
        2 * Complex.I * (Ay w : ℂ) * covY U w - ((Ay w ^ 2 : ℝ) : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I) := by
    have hpy := ((hasDerivAt_line_yC hYd).add (((hasDerivAt_line_yR hAyd).ofReal_comp.const_mul Complex.I).mul (hasDerivAt_line_yC hUd))).mul hexp_y
    have hd : dyC (fun v => (covY U v + Complex.I * (Ay v : ℂ) * U.1 v) * Complex.exp ((ξ v : ℂ) * Complex.I)) w = _ := hpy.deriv
    rw [hd]; simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_zero, mul_zero, add_zero]
    have hU_dy : dyC U.1 w = covY U w + Complex.I * (U.2.2 w : ℂ) * U.1 w := by unfold covY; dsimp only [dyC]; ring
    unfold covYC; rw [hU_dy]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hdx_ux, hdy_uy, ← add_mul]; congr 1
  have hdiv_c : ((dx Ax w : ℝ) : ℂ) + ((dy Ay w : ℝ) : ℂ) = 0 := by exact_mod_cast hAc_div w hw
  have hcov_l := cov_lap_eq hmin w hw
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_add] at hdiv_c hcov_l ⊢
  linear_combination hcov_l + Complex.I * U.1 w * hdiv_c

private lemma homotopy_continuousOn_closure {ωx ωy : ℂ → ℝ}
    (hωx_c : ContinuousOn ωx (closure unitDisk)) (hωy_c : ContinuousOn ωy (closure unitDisk)) :
    ContinuousOn (fun z : ℂ => ∫ t in (0 : ℝ)..1, (z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z)))
      (closure unitDisk) := by
  obtain ⟨Mx, hMx⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hωx_c
  obtain ⟨My, hMy⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hωy_c
  have hM0 : 0 ≤ max 0 Mx + max 0 My := by positivity
  intro z hz
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  have hcl_mul : ∀ w ∈ closure unitDisk, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ closure unitDisk :=
    fun w hw t ht => by
      rw [unitDisk_closure, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hw1 : ‖w‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hw
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw1
  have hrew : ∀ w : ℂ, (∫ t in (0 : ℝ)..1, (w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w))) =
      ∫ t in Ioc (0 : ℝ) 1, (w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w)) :=
    fun w => intervalIntegral.integral_of_le (by norm_num)
  have hξ_t : Tendsto (fun w : ℂ => ∫ t in Ioc (0 : ℝ) 1, (w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w)))
      (𝓝[closure unitDisk] z) (𝓝 (∫ t in Ioc (0 : ℝ) 1, (z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max 0 Mx + max 0 My) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hp : ContinuousOn (fun t : ℝ => (t : ℂ) * w) (Ioc 0 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      exact ((continuousOn_const.mul (hωx_c.comp hp fun t ht => hcl_mul w hw t ⟨ht.1.le, ht.2⟩)).add
        (continuousOn_const.mul (hωy_c.comp hp fun t ht => hcl_mul w hw t ⟨ht.1.le, ht.2⟩))).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hw1 : ‖w‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hw
      have htw := hcl_mul w hw t ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs]
      calc |w.re * ωx ((t : ℂ) * w) + w.im * ωy ((t : ℂ) * w)|
          ≤ |w.re| * |ωx ((t : ℂ) * w)| + |w.im| * |ωy ((t : ℂ) * w)| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ 1 * max 0 Mx + 1 * max 0 My := by
              gcongr
              · exact (Complex.abs_re_le_norm w).trans hw1
              · exact (by simpa [Real.norm_eq_abs] using hMx _ htw : |ωx _| ≤ Mx).trans (le_max_right _ _)
              · exact (Complex.abs_im_le_norm w).trans hw1
              · exact (by simpa [Real.norm_eq_abs] using hMy _ htw : |ωy _| ≤ My).trans (le_max_right _ _)
        _ = max 0 Mx + max 0 My := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hmaps : MapsTo (fun w : ℂ => (t : ℂ) * w) (closure unitDisk) (closure unitDisk) :=
        fun w hw => hcl_mul w hw t ⟨ht.1.le, ht.2⟩
      have hc1 : ContinuousWithinAt (fun w : ℂ => w.re * ωx ((t : ℂ) * w)) (closure unitDisk) z :=
        Complex.continuous_re.continuousWithinAt.mul
          ((hωx_c _ (hmaps hz)).comp (continuous_const.mul continuous_id).continuousWithinAt hmaps)
      have hc2 : ContinuousWithinAt (fun w : ℂ => w.im * ωy ((t : ℂ) * w)) (closure unitDisk) z :=
        Complex.continuous_im.continuousWithinAt.mul
          ((hωy_c _ (hmaps hz)).comp (continuous_const.mul continuous_id).continuousWithinAt hmaps)
      exact (hc1.add hc2).tendsto
  exact hξ_t.congr' (Eventually.of_forall fun w => (hrew w).symm) |> fun ht => by rwa [← hrew z] at ht

private lemma minim_coulomb_gauge {K h L : ℝ} {U : Field}
    (hmin : minimF K h U) (hB_cd : ContDiff ℝ ⊤ (magB U))
    (hnorm_le : ∀ w ∈ closure unitDisk, ‖U.1 w‖ ≤ 1)
    (hL_cov : ∀ w ∈ closure unitDisk, Real.sqrt (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) ≤ L)
    (hL_pos : 0 < L)
    (hAc_bd : ∀ w ∈ closure unitDisk,
      Real.sqrt (greenAx (magB U) w ^ 2 + greenAy (magB U) w ^ 2) ≤ (1 : ℝ) / 10 ^ 6 * L) :
    let B := magB U
    let Ax := greenAx B
    let Ay := greenAy B
    let M_L := K ^ 2 / 2 + 2 * ((1 : ℝ) / 10 ^ 6 * L) * L + ((1 : ℝ) / 10 ^ 6 * L) ^ 2
    ∃ ξ : ℂ → ℝ,
      let u : ℂ → ℂ := fun w => U.1 w * Complex.exp ((ξ w : ℂ) * Complex.I)
      let ux : ℂ → ℂ := fun w => (covX U w + Complex.I * (Ax w : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
      let uy : ℂ → ℂ := fun w => (covY U w + Complex.I * (Ay w : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
      let uL : ℂ → ℂ := fun w =>
        (((K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 w +
          2 * Complex.I * ((Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w) -
          ((Ax w ^ 2 + Ay w ^ 2 : ℝ) : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
      ContinuousOn ξ (closure unitDisk) ∧
      ContDiffOn ℝ 2 ξ unitDisk ∧
      ContDiffOn ℝ 1 Ax unitDisk ∧
      ContDiffOn ℝ 1 Ay unitDisk ∧
      ContDiffOn ℝ 2 u unitDisk ∧
      (∀ w ∈ unitDisk, dxC u w = ux w) ∧
      (∀ w ∈ unitDisk, dyC u w = uy w) ∧
      (∀ w ∈ unitDisk, dxC ux w + dyC uy w = uL w) ∧
      (∀ w ∈ closure unitDisk, ‖uL w‖ ≤ M_L) ∧
      (∀ w ∈ frontier unitDisk, w.re * ux w + w.im * uy w = 0) := by
  have hU := hmin.1
  set B := magB U
  set Ax := greenAx B
  set Ay := greenAy B
  have ⟨hψ_cd, hψ_dx, hψ_dy, _, hAc_div, hAc_curl⟩ := greenPsi_c2_and_pde (hB_cd.of_le (by simp))
  have hAx_cd1 : ContDiffOn ℝ 1 Ax unitDisk := by
    have h1 : ContDiffOn ℝ 1 (dy (greenPsi B)) unitDisk := by
      have heq : EqOn (dy (greenPsi B)) (fun w => (fderiv ℝ (greenPsi B) w) Complex.I) unitDisk :=
        fun w hw => dy_eq_fderiv ((hψ_cd.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num))
      exact (((hψ_cd.fderiv_of_isOpen unitDisk_isOpen (m := 1) (by norm_num)).clm_apply contDiffOn_const)).congr heq
    exact h1.neg.congr fun w hw => by dsimp only [Ax]; linarith [hψ_dy w hw]
  have hAy_cd1 : ContDiffOn ℝ 1 Ay unitDisk := by
    have h1 : ContDiffOn ℝ 1 (dx (greenPsi B)) unitDisk := by
      have heq : EqOn (dx (greenPsi B)) (fun w => (fderiv ℝ (greenPsi B) w) 1) unitDisk :=
        fun w hw => dx_eq_fderiv ((hψ_cd.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num))
      exact (((hψ_cd.fderiv_of_isOpen unitDisk_isOpen (m := 1) (by norm_num)).clm_apply contDiffOn_const)).congr heq
    exact h1.congr fun w hw => (hψ_dx w hw).symm
  set ωx : ℂ → ℝ := fun w => Ax w - U.2.1 w
  set ωy : ℂ → ℝ := fun w => Ay w - U.2.2 w
  have hωx_cd1 : ContDiffOn ℝ 1 ωx unitDisk := hAx_cd1.sub (hU.2.1.of_le (by simp)).contDiffOn
  have hωy_cd1 : ContDiffOn ℝ 1 ωy unitDisk := hAy_cd1.sub (hU.2.2.of_le (by simp)).contDiffOn
  have hωx_c : ContinuousOn ωx (closure unitDisk) :=
    (greenAx_continuousOn_closure hB_cd.continuous.continuousOn).sub hU.2.1.continuous.continuousOn
  have hωy_c : ContinuousOn ωy (closure unitDisk) :=
    (greenAy_continuousOn_closure hB_cd.continuous.continuousOn).sub hU.2.2.continuous.continuousOn
  have hω_curl : ∀ w ∈ unitDisk, dx ωy w = dy ωx w := fun w hw => by
    have hd1 : DifferentiableAt ℝ Ay w := (hAy_cd1.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ U.2.2 w := (hU.2.2.differentiable (by simp)).differentiableAt
    have hd3 : DifferentiableAt ℝ Ax w := (hAx_cd1.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
    have hd4 : DifferentiableAt ℝ U.2.1 w := (hU.2.1.differentiable (by simp)).differentiableAt
    have hx : dx ωy w = dx Ay w - dx U.2.2 w := by
      unfold ωy; rw [show (fun v => Ay v - U.2.2 v) = fun v => Ay v + (-U.2.2) v from rfl,
        dx_add hd1 hd2.neg, show dx (-U.2.2) w = -dx U.2.2 w by unfold dx; exact deriv.neg]; ring
    have hy : dy ωx w = dy Ax w - dy U.2.1 w := by
      unfold ωx; rw [show (fun v => Ax v - U.2.1 v) = fun v => Ax v + (-U.2.1) v from rfl,
        dy_add hd3 hd4.neg, show dy (-U.2.1) w = -dy U.2.1 w by unfold dy; exact deriv.neg]; ring
    have hc := hAc_curl w hw
    change dx Ay w - dy Ax w = dx U.2.2 w - dy U.2.1 w at hc
    linarith
  set ξ : ℂ → ℝ := fun z => ∫ t in (0 : ℝ)..1, (z.re * ωx ((t : ℂ) * z) + z.im * ωy ((t : ℂ) * z))
  have hξ_fd : ∀ z ∈ unitDisk, HasFDerivAt ξ (ωx z • Complex.reCLM + ωy z • Complex.imCLM) z :=
    fun z hz => homotopy_hasFDerivAt_c1 hωx_cd1 hωy_cd1 hω_curl hz
  have hξ_cd2 : ContDiffOn ℝ 2 ξ unitDisk := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen unitDisk_isOpen]
    refine ⟨fun z hz => (hξ_fd z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((hωx_cd1.smul contDiffOn_const).add (hωy_cd1.smul contDiffOn_const)).congr
      fun z hz => (hξ_fd z hz).fderiv
  have hξ_c : ContinuousOn ξ (closure unitDisk) := homotopy_continuousOn_closure hωx_c hωy_c
  set u : ℂ → ℂ := fun w => U.1 w * Complex.exp ((ξ w : ℂ) * Complex.I)
  have hu_cd2 : ContDiffOn ℝ 2 u unitDisk :=
    (hU.1.of_le (by simp)).contDiffOn.mul
      (Complex.contDiff_exp.comp_contDiffOn ((Complex.ofRealCLM.contDiff.comp_contDiffOn hξ_cd2).mul contDiffOn_const))
  set ux : ℂ → ℂ := fun w => (covX U w + Complex.I * (Ax w : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
  set uy : ℂ → ℂ := fun w => (covY U w + Complex.I * (Ay w : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
  set uL : ℂ → ℂ := fun w =>
    (((K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 w +
      2 * Complex.I * ((Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w) -
      ((Ax w ^ 2 + Ay w ^ 2 : ℝ) : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
  have hdx_u : ∀ w ∈ unitDisk, dxC u w = ux w := fun w hw => by
    have hUd : DifferentiableAt ℝ U.1 w := (hU.1.differentiable (by simp)).differentiableAt
    have hξd := (hξ_fd w hw).differentiableAt
    have hdx_ξ : dx ξ w = ωx w := by rw [dx_eq_fderiv hξd, (hξ_fd w hw).fderiv]; simp
    have hξl : HasDerivAt (fun t : ℝ => ξ (w + (t : ℂ))) (ωx w) 0 := hdx_ξ ▸ hasDerivAt_line_xR hξd
    have he : HasDerivAt (fun t : ℝ => Complex.exp ((ξ (w + (t : ℂ)) : ℂ) * Complex.I))
        (Complex.exp ((ξ w : ℂ) * Complex.I) * ((ωx w : ℂ) * Complex.I)) 0 :=
      ((Complex.hasDerivAt_exp _).comp 0 (hξl.ofReal_comp.mul_const Complex.I)).congr_deriv (by simp)
    have hmul := (hasDerivAt_line_xC hUd).mul he
    have hd : dxC u w = _ := hmul.deriv
    rw [hd]; simp only [Complex.ofReal_zero, add_zero]; dsimp only [ux, covX, ωx]
    rw [show deriv (fun t : ℝ => U.1 (w + (t : ℂ))) 0 = dxC U.1 w from rfl]; push_cast; ring
  have hdy_u : ∀ w ∈ unitDisk, dyC u w = uy w := fun w hw => by
    have hUd : DifferentiableAt ℝ U.1 w := (hU.1.differentiable (by simp)).differentiableAt
    have hξd := (hξ_fd w hw).differentiableAt
    have hdy_ξ : dy ξ w = ωy w := by rw [dy_eq_fderiv hξd, (hξ_fd w hw).fderiv]; simp
    have hξl : HasDerivAt (fun t : ℝ => ξ (w + Complex.I * (t : ℂ))) (ωy w) 0 := hdy_ξ ▸ hasDerivAt_line_yR hξd
    have he : HasDerivAt (fun t : ℝ => Complex.exp ((ξ (w + Complex.I * (t : ℂ)) : ℂ) * Complex.I))
        (Complex.exp ((ξ w : ℂ) * Complex.I) * ((ωy w : ℂ) * Complex.I)) 0 :=
      ((Complex.hasDerivAt_exp _).comp 0 (hξl.ofReal_comp.mul_const Complex.I)).congr_deriv (by simp)
    have hmul := (hasDerivAt_line_yC hUd).mul he
    have hd : dyC u w = _ := hmul.deriv
    rw [hd]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; dsimp only [uy, covY, ωy]
    rw [show deriv (fun t : ℝ => U.1 (w + Complex.I * (t : ℂ))) 0 = dyC U.1 w from rfl]; push_cast; ring
  have hlap_u : ∀ w ∈ unitDisk, dxC ux w + dyC uy w = uL w := fun w hw =>
    gauge_lap_eq hmin hAx_cd1 hAy_cd1 hAc_div hξ_fd hw
  have hML_bd : ∀ w ∈ closure unitDisk,
      ‖uL w‖ ≤ K ^ 2 / 2 + 2 * ((1 : ℝ) / 10 ^ 6 * L) * L + ((1 : ℝ) / 10 ^ 6 * L) ^ 2 := fun w hw => by
    have hnu := hnorm_le w hw
    have hcov := hL_cov w hw
    have hA := hAc_bd w hw
    have hcs : ‖(Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w‖ ≤
        Real.sqrt (Ax w ^ 2 + Ay w ^ 2) * Real.sqrt (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) := by
      have h1 : ‖(Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w‖ ≤
          |Ax w| * ‖covX U w‖ + |Ay w| * ‖covY U w‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs])
      have h2 := cs_two_nonneg (abs_nonneg (Ax w)) (abs_nonneg (Ay w)) (norm_nonneg (covX U w)) (norm_nonneg (covY U w))
      rw [sq_abs, sq_abs] at h2
      exact h1.trans h2
    have hpot : ‖((K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 w‖ ≤ K ^ 2 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have h1 : |‖U.1 w‖ ^ 2 - 1| ≤ 1 := abs_le.2 ⟨by nlinarith [norm_nonneg (U.1 w)], by nlinarith [norm_nonneg (U.1 w)]⟩
      calc K ^ 2 / 2 * |‖U.1 w‖ ^ 2 - 1| * ‖U.1 w‖ ≤ K ^ 2 / 2 * 1 * 1 := by gcongr
        _ = K ^ 2 / 2 := by ring
    have hA2 : ‖((Ax w ^ 2 + Ay w ^ 2 : ℝ) : ℂ) * U.1 w‖ ≤ ((1 : ℝ) / 10 ^ 6 * L) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsq : Ax w ^ 2 + Ay w ^ 2 ≤ ((1 : ℝ) / 10 ^ 6 * L) ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ Ax w ^ 2 + Ay w ^ 2)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
      exact (mul_le_mul_of_nonneg_left hnu (by positivity)).trans (by rw [mul_one]; exact hsq)
    unfold uL
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri1 := norm_sub_le
      (((K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 w +
        2 * Complex.I * ((Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w))
      (((Ax w ^ 2 + Ay w ^ 2 : ℝ) : ℂ) * U.1 w)
    have htri2 := norm_add_le
      (((K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 w)
      (2 * Complex.I * ((Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w))
    have hmid : ‖2 * Complex.I * ((Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w)‖ ≤
        2 * (((1 : ℝ) / 10 ^ 6 * L) * L) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hA hcov (Real.sqrt_nonneg _) (by positivity))) (by norm_num)
    linarith
  have hbd_u : ∀ w ∈ frontier unitDisk, w.re * ux w + w.im * uy w = 0 := fun w hw => by
    have h1 := cov_bdry_eq hmin w hw
    have h2 := greenA_dot_normal_eq_zero B (by simpa [unitDisk_frontier, mem_sphere_zero_iff_norm] using hw)
    dsimp only [ux, uy]
    have h2c : ((w.re * Ax w + w.im * Ay w : ℝ) : ℂ) = 0 := by exact_mod_cast h2
    push_cast at h2c
    linear_combination Complex.exp ((ξ w : ℂ) * Complex.I) * (h1 + Complex.I * U.1 w * h2c)
  exact ⟨ξ, hξ_c, hξ_cd2, hAx_cd1, hAy_cd1, hu_cd2, hdx_u, hdy_u, hlap_u, hML_bd, hbd_u⟩

/-- Uniform covariant gradient bound: ‖D_A U‖_{L^∞(closure Ω)} ≤ 1000 * K for large K and h^4 ≤ K. -/
theorem minim_covGrad_le {K h : ℝ} {U : Field}
    (hK : (10 : ℝ) ^ 16 ≤ K) (hh : 0 < h) (hhK : h ^ 4 ≤ K) (hmin : minimF K h U) :
    ∀ z ∈ closure unitDisk, Real.sqrt (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) ≤ 1000 * K := by
  have hU := hmin.1
  have hnorm_le : ∀ z ∈ closure unitDisk, ‖U.1 z‖ ≤ 1 :=
    minim_norm_le_one (by linarith) hmin
  have hcov_c : Continuous (fun z => Real.sqrt (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2)) :=
    Real.continuous_sqrt.comp (((cont_covX hU).norm.pow 2).add ((cont_covY hU).norm.pow 2))
  obtain ⟨z_max, hz_max, hmax⟩ := unitDisk_isCompact_closure.exists_isMaxOn
    (⟨0, subset_closure (by simp [unitDisk])⟩ : (closure unitDisk).Nonempty) hcov_c.continuousOn
  set L := Real.sqrt (‖covX U z_max‖ ^ 2 + ‖covY U z_max‖ ^ 2)
  suffices hL_le : L ≤ 1000 * K from fun z hz => (hmax hz).trans hL_le
  by_contra hL_gt; push Not at hL_gt
  have hL_pos : 0 < L := by linarith
  have hL_cov : ∀ w ∈ closure unitDisk, Real.sqrt (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) ≤ L := fun w hw => hmax hw
  -- Step 1: |∇B| ≤ L on unitDisk, hence |B w| ≤ 4 * √L * √h, hence |A_c w| ≤ 10^(-6) * L!
  set B := magB U
  have hB_cd : ContDiff ℝ ⊤ B := contDiff_top_magB hU
  have hB_grad : ∀ w ∈ unitDisk, Real.sqrt (dx B w ^ 2 + dy B w ^ 2) ≤ L := fun w hw => by
    have h1 := magB_dx_eq hmin w hw
    have h2 := magB_dy_eq hmin w hw
    have hnu : ‖U.1 w‖ ≤ 1 := hnorm_le w (subset_closure hw)
    have hnu2 : ‖U.1 w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (U.1 w)]
    have hdx_b : dx B w ^ 2 ≤ ‖covY U w‖ ^ 2 := by
      rw [h1, neg_sq]
      calc (covY U w * starRingEnd ℂ (U.1 w)).im ^ 2
          = |(covY U w * starRingEnd ℂ (U.1 w)).im| ^ 2 := (sq_abs _).symm
        _ ≤ ‖covY U w * starRingEnd ℂ (U.1 w)‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖covY U w‖ ^ 2 * ‖U.1 w‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ ‖covY U w‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hnu2 (sq_nonneg _)
        _ = ‖covY U w‖ ^ 2 := mul_one _
    have hdy_b : dy B w ^ 2 ≤ ‖covX U w‖ ^ 2 := by
      rw [h2]
      calc (covX U w * starRingEnd ℂ (U.1 w)).im ^ 2
          = |(covX U w * starRingEnd ℂ (U.1 w)).im| ^ 2 := (sq_abs _).symm
        _ ≤ ‖covX U w * starRingEnd ℂ (U.1 w)‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
        _ = ‖covX U w‖ ^ 2 * ‖U.1 w‖ ^ 2 := by rw [norm_mul, Complex.norm_conj, mul_pow]
        _ ≤ ‖covX U w‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hnu2 (sq_nonneg _)
        _ = ‖covX U w‖ ^ 2 := mul_one _
    exact (Real.sqrt_le_sqrt (by linarith)).trans (hL_cov w (subset_closure hw))
  have hh_le_L : h ≤ L := by
    have hh_le_K : h ≤ K := by
      by_cases h1 : h ≤ 1
      · linarith
      · push Not at h1; nlinarith [show 1 ≤ h ^ 2 by nlinarith, sq_nonneg (h ^ 2)]
    linarith
  have hh_le_sL : h ≤ Real.sqrt L := by
    have h1 : h ^ 4 ≤ L := by linarith
    have h2 : h ^ 2 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (sq_nonneg h) hL_pos.le]; linarith
    have h3 : h ≤ Real.sqrt (Real.sqrt L) := by
      rw [Real.le_sqrt hh.le (Real.sqrt_nonneg L)]; exact h2
    have h1_sL : 1 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
    have hss : Real.sqrt (Real.sqrt L) ≤ Real.sqrt L :=
      (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩
    exact h3.trans hss
  have hB_sup : ∀ w ∈ closure unitDisk, |B w| ≤ 4 * Real.sqrt L * Real.sqrt h := fun w hw => by
    have h1 := abs_magB_sub_le hmin hh hL_pos hB_grad w hw
    have h3h : 3 * h ≤ 3 * Real.sqrt L * Real.sqrt h := by
      have : Real.sqrt h ≤ Real.sqrt L := Real.sqrt_le_sqrt hh_le_L
      nlinarith [Real.sq_sqrt hh.le, Real.sqrt_nonneg h, Real.sqrt_nonneg L]
    have hMB : |B w - h| ≤ 3 * Real.sqrt L * Real.sqrt h := h1.trans (max_le h3h le_rfl)
    have htri : |B w| ≤ |B w - h| + h := by
      have := abs_add_le (B w - h) h; rw [abs_of_pos hh] at this; simpa using this
    have hh_le_prod : h ≤ Real.sqrt L * Real.sqrt h := by
      have : Real.sqrt h ≤ Real.sqrt L := Real.sqrt_le_sqrt hh_le_L
      nlinarith [Real.sq_sqrt hh.le, Real.sqrt_nonneg h]
    linarith
  have hB_l2 : ∫ w in unitDisk, B w ^ 2 ≤ 9 * h ^ 2 := by
    have hEB : ∫ w in unitDisk, (B w - h) ^ 2 ≤ h ^ 2 := by
      have h1 : ∫ w in unitDisk, (B w - h) ^ 2 / 2 ≤ glE K h U :=
        setIntegral_mono_on
          (hint_unitDisk_of_cont (((hB_cd.continuous.sub continuous_const).pow 2).div_const 2))
          (hint_unitDisk_of_cont (by
            unfold glG
            exact ((((cont_covX hU).norm.pow 2).add ((cont_covY hU).norm.pow 2)).add
              ((hB_cd.continuous.sub continuous_const).pow 2)).add
              ((continuous_const.mul ((continuous_const.sub (hU.1.continuous.norm.pow 2)).pow 2)).div_const 4) |>.div_const 2))
          unitDisk_isOpen.measurableSet fun w _ => by
            unfold glG; linarith [sq_nonneg ‖covX U w‖, sq_nonneg ‖covY U w‖,
              show 0 ≤ K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 4 by positivity]
      rw [integral_div] at h1; linarith [minim_energy_le hmin]
    have hfin : IsFiniteMeasure (volume.restrict unitDisk) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono subset_closure) unitDisk_isCompact_closure.measure_lt_top⟩
    have hiB2 : IntegrableOn (fun w => 2 * (B w - h) ^ 2) unitDisk volume :=
      (hint_unitDisk_of_cont ((hB_cd.continuous.sub continuous_const).pow 2)).const_mul 2
    have hpw : ∫ w in unitDisk, B w ^ 2 ≤ ∫ w in unitDisk, (2 * h ^ 2 + 2 * (B w - h) ^ 2) :=
      setIntegral_mono_on (hint_unitDisk_of_cont (hB_cd.continuous.pow 2))
        ((integrable_const _).add hiB2)
        unitDisk_isOpen.measurableSet fun w _ => by nlinarith [sq_nonneg (B w - 2 * h)]
    rw [integral_add (f := fun _ => 2 * h ^ 2) (g := fun w => 2 * (B w - h) ^ 2) (integrable_const _) hiB2,
        integral_const_mul (2 : ℝ) (fun w => (B w - h) ^ 2), setIntegral_const, smul_eq_mul,
        show volume.real unitDisk = Real.pi by
          simpa [unitDisk] using volume_real_ball (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 1)] at hpw
    nlinarith [Real.pi_lt_d2, sq_nonneg h, hEB, hpw]
  set Ax := greenAx B; set Ay := greenAy B
  have hAc_bd : ∀ z ∈ closure unitDisk, Real.sqrt (Ax z ^ 2 + Ay z ^ 2) ≤ (1 : ℝ) / 10 ^ 6 * L :=
    greenA_sup_bound hK hh hhK hL_gt hh_le_L hB_cd hB_sup hB_l2
  -- Step 2: Coulomb gauge ξ on unitDisk with ∇ξ = A_c - U.2; apply grad_bound_of_kelvin_lap to u = U.1 * exp(i ξ)!
  obtain ⟨ξ, hξ_c, hξ_cd2, hAx_cd1, hAy_cd1, hu_cd2, hdx_u, hdy_u, hlap_u, hML_bd, hbd_u⟩ :=
    minim_coulomb_gauge hmin hB_cd hnorm_le hL_cov hL_pos hAc_bd
  set u : ℂ → ℂ := fun w => U.1 w * Complex.exp ((ξ w : ℂ) * Complex.I)
  set ux : ℂ → ℂ := fun w => (covX U w + Complex.I * (Ax w : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
  set uy : ℂ → ℂ := fun w => (covY U w + Complex.I * (Ay w : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
  set uL : ℂ → ℂ := fun w =>
    (((K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 w +
      2 * Complex.I * ((Ax w : ℂ) * covX U w + (Ay w : ℂ) * covY U w) -
      ((Ax w ^ 2 + Ay w ^ 2 : ℝ) : ℂ) * U.1 w) * Complex.exp ((ξ w : ℂ) * Complex.I)
  set ρ := 2000 / L
  have hρ0 : 0 < ρ := by positivity
  have hρ8 : ρ ≤ 1 / 8 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
  set M_L := K ^ 2 / 2 + 2 * ((1 : ℝ) / 10 ^ 6 * L) * L + ((1 : ℝ) / 10 ^ 6 * L) ^ 2
  have hce : ContinuousOn (fun w => Complex.exp ((ξ w : ℂ) * Complex.I)) (closure unitDisk) :=
    Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hξ_c).mul continuousOn_const)
  have hAcx_c := greenAx_continuousOn_closure hB_cd.continuous.continuousOn
  have hAcy_c := greenAy_continuousOn_closure hB_cd.continuous.continuousOn
  have hux_c : ContinuousOn ux (closure unitDisk) :=
    ((cont_covX hU).continuousOn.add ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hAcx_c)).mul hU.1.continuous.continuousOn)).mul hce
  have huy_c : ContinuousOn uy (closure unitDisk) :=
    ((cont_covY hU).continuousOn.add ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hAcy_c)).mul hU.1.continuous.continuousOn)).mul hce
  have huL_c : ContinuousOn uL (closure unitDisk) :=
    ((((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ((hU.1.continuous.norm.pow 2).continuousOn.sub continuousOn_const))).mul hU.1.continuous.continuousOn).add
      (continuousOn_const.mul (((Complex.continuous_ofReal.comp_continuousOn hAcx_c).mul (cont_covX hU).continuousOn).add
        ((Complex.continuous_ofReal.comp_continuousOn hAcy_c).mul (cont_covY hU).continuousOn)))).sub
      ((Complex.continuous_ofReal.comp_continuousOn ((hAcx_c.pow 2).add (hAcy_c.pow 2))).mul hU.1.continuous.continuousOn)).mul hce
  have hu_re_grad := grad_bound_of_kelvin_lap hz_max hρ0 hρ8 zero_le_one (by positivity : 0 ≤ M_L)
    (Complex.reCLM.contDiff.comp_contDiffOn hu_cd2)
    (Complex.continuous_re.comp_continuousOn (hU.1.continuous.continuousOn.mul hce))
    (Complex.continuous_re.comp_continuousOn hux_c)
    (Complex.continuous_re.comp_continuousOn huy_c)
    (Complex.continuous_re.comp_continuousOn huL_c)
    (fun w hw => by
      have hd := (hu_cd2.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
      change dx (fun v => (u v).re) w = (ux w).re
      rw [← dxC_re hd, hdx_u w hw])
    (fun w hw => by
      have hd := (hu_cd2.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
      change dy (fun v => (u v).re) w = (uy w).re
      rw [← dyC_re hd, hdy_u w hw])
    (fun w hw => by
      have hevx : dx (fun v => (u v).re) =ᶠ[𝓝 w] fun v => (ux v).re :=
        Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hw) fun v hv => by
          have hd := (hu_cd2.contDiffAt (unitDisk_isOpen.mem_nhds hv)).differentiableAt (by norm_num)
          change dx (fun q => (u q).re) v = (ux v).re; rw [← dxC_re hd, hdx_u v hv]
      have hevy : dy (fun v => (u v).re) =ᶠ[𝓝 w] fun v => (uy v).re :=
        Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hw) fun v hv => by
          have hd := (hu_cd2.contDiffAt (unitDisk_isOpen.mem_nhds hv)).differentiableAt (by norm_num)
          change dy (fun q => (u q).re) v = (uy v).re; rw [← dyC_re hd, hdy_u v hv]
      have hdx_ux_d : DifferentiableAt ℝ ux w :=
        (((contDiff_covX hU).of_le (by norm_num)).contDiffAt.add
          ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp w (hAx_cd1.contDiffAt (unitDisk_isOpen.mem_nhds hw)))).mul
            (hU.1.of_le (by simp)).contDiffAt)).mul
          (Complex.contDiff_exp.contDiffAt.comp w ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
            ((hξ_cd2.of_le (by norm_num)).contDiffAt (unitDisk_isOpen.mem_nhds hw))).mul contDiffAt_const))
          |>.differentiableAt (by norm_num)
      have hdy_uy_d : DifferentiableAt ℝ uy w :=
        (((contDiff_covY hU).of_le (by norm_num)).contDiffAt.add
          ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp w (hAy_cd1.contDiffAt (unitDisk_isOpen.mem_nhds hw)))).mul
            (hU.1.of_le (by simp)).contDiffAt)).mul
          (Complex.contDiff_exp.contDiffAt.comp w ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
            ((hξ_cd2.of_le (by norm_num)).contDiffAt (unitDisk_isOpen.mem_nhds hw))).mul contDiffAt_const))
          |>.differentiableAt (by norm_num)
      have htx : (fun t : ℝ => dx (fun v => (u v).re) (w + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => (ux (w + (t : ℂ))).re :=
        (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add w :
          Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w)).eventually hevx
      have hty : (fun t : ℝ => dy (fun v => (u v).re) (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => (uy (w + Complex.I * (t : ℂ))).re :=
        (by simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add w :
          Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w)).eventually hevy
      unfold lap
      change deriv (fun t : ℝ => dx (fun v => (u v).re) (w + (t : ℂ))) 0 +
        deriv (fun t : ℝ => dy (fun v => (u v).re) (w + Complex.I * (t : ℂ))) 0 = (uL w).re
      rw [htx.deriv_eq, hty.deriv_eq]
      change dx (fun v => (ux v).re) w + dy (fun v => (uy v).re) w = (uL w).re
      rw [← dxC_re hdx_ux_d, ← dyC_re hdy_uy_d, ← Complex.add_re, hlap_u w hw])
    (fun w hw => by
      have := congrArg Complex.re (hbd_u w hw)
      simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
      exact this)
    (fun w hw => (Complex.abs_re_le_norm (u w)).trans (by
      dsimp only [u]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hnorm_le w hw))
    (fun w hw => (Complex.abs_re_le_norm (uL w)).trans (hML_bd w hw))
  have hu_im_grad := grad_bound_of_kelvin_lap hz_max hρ0 hρ8 zero_le_one (by positivity : 0 ≤ M_L)
    (Complex.imCLM.contDiff.comp_contDiffOn hu_cd2)
    (Complex.continuous_im.comp_continuousOn (hU.1.continuous.continuousOn.mul hce))
    (Complex.continuous_im.comp_continuousOn hux_c)
    (Complex.continuous_im.comp_continuousOn huy_c)
    (Complex.continuous_im.comp_continuousOn huL_c)
    (fun w hw => by
      have hd := (hu_cd2.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
      change dx (fun v => (u v).im) w = (ux w).im; rw [← dxC_im hd, hdx_u w hw])
    (fun w hw => by
      have hd := (hu_cd2.contDiffAt (unitDisk_isOpen.mem_nhds hw)).differentiableAt (by norm_num)
      change dy (fun v => (u v).im) w = (uy w).im; rw [← dyC_im hd, hdy_u w hw])
    (fun w hw => by
      have hevx : dx (fun v => (u v).im) =ᶠ[𝓝 w] fun v => (ux v).im :=
        Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hw) fun v hv => by
          have hd := (hu_cd2.contDiffAt (unitDisk_isOpen.mem_nhds hv)).differentiableAt (by norm_num)
          change dx (fun q => (u q).im) v = (ux v).im; rw [← dxC_im hd, hdx_u v hv]
      have hevy : dy (fun v => (u v).im) =ᶠ[𝓝 w] fun v => (uy v).im :=
        Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hw) fun v hv => by
          have hd := (hu_cd2.contDiffAt (unitDisk_isOpen.mem_nhds hv)).differentiableAt (by norm_num)
          change dy (fun q => (u q).im) v = (uy v).im; rw [← dyC_im hd, hdy_u v hv]
      have hdx_ux_d : DifferentiableAt ℝ ux w :=
        (((contDiff_covX hU).of_le (by norm_num)).contDiffAt.add
          ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp w (hAx_cd1.contDiffAt (unitDisk_isOpen.mem_nhds hw)))).mul
            (hU.1.of_le (by simp)).contDiffAt)).mul
          (Complex.contDiff_exp.contDiffAt.comp w ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
            ((hξ_cd2.of_le (by norm_num)).contDiffAt (unitDisk_isOpen.mem_nhds hw))).mul contDiffAt_const))
          |>.differentiableAt (by norm_num)
      have hdy_uy_d : DifferentiableAt ℝ uy w :=
        (((contDiff_covY hU).of_le (by norm_num)).contDiffAt.add
          ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp w (hAy_cd1.contDiffAt (unitDisk_isOpen.mem_nhds hw)))).mul
            (hU.1.of_le (by simp)).contDiffAt)).mul
          (Complex.contDiff_exp.contDiffAt.comp w ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
            ((hξ_cd2.of_le (by norm_num)).contDiffAt (unitDisk_isOpen.mem_nhds hw))).mul contDiffAt_const))
          |>.differentiableAt (by norm_num)
      have htx : (fun t : ℝ => dx (fun v => (u v).im) (w + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => (ux (w + (t : ℂ))).im :=
        (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add w :
          Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w)).eventually hevx
      have hty : (fun t : ℝ => dy (fun v => (u v).im) (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => (uy (w + Complex.I * (t : ℂ))).im :=
        (by simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add w :
          Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w)).eventually hevy
      unfold lap
      change deriv (fun t : ℝ => dx (fun v => (u v).im) (w + (t : ℂ))) 0 +
        deriv (fun t : ℝ => dy (fun v => (u v).im) (w + Complex.I * (t : ℂ))) 0 = (uL w).im
      rw [htx.deriv_eq, hty.deriv_eq]
      change dx (fun v => (ux v).im) w + dy (fun v => (uy v).im) w = (uL w).im
      rw [← dxC_im hdx_ux_d, ← dyC_im hdy_uy_d, ← Complex.add_im, hlap_u w hw])
    (fun w hw => by
      have := congrArg Complex.im (hbd_u w hw)
      simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
      exact this)
    (fun w hw => (Complex.abs_im_le_norm (u w)).trans (by
      dsimp only [u]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hnorm_le w hw))
    (fun w hw => (Complex.abs_im_le_norm (uL w)).trans (hML_bd w hw))
  have hbound_num : 3 * ρ * M_L + 528 * 1 / ρ ≤ 3 / 10 * L := by
    dsimp only [ρ, M_L]
    have hK2 : K ^ 2 ≤ L ^ 2 / 10 ^ 6 := by nlinarith
    have h1 : 3 * (2000 / L) * (K ^ 2 / 2 + 2 * (1 / 10 ^ 6 * L) * L + (1 / 10 ^ 6 * L) ^ 2) +
        528 * 1 / (2000 / L) ≤ 3 / 10 * L := by
      have heq : 3 * (2000 / L) * (K ^ 2 / 2 + 2 * (1 / 10 ^ 6 * L) * L + (1 / 10 ^ 6 * L) ^ 2) +
          528 * 1 / (2000 / L) = 3000 * K ^ 2 / L + (12 / 10 ^ 3 + 6 / 10 ^ 9 + 528 / 2000) * L := by
        field_simp [hL_pos.ne']; ring
      rw [heq]
      have h2 : 3000 * K ^ 2 / L ≤ 3 / 1000 * L := by
        rw [div_le_iff₀ hL_pos]; nlinarith
      linarith
    exact h1
  have huxy_sq : ‖ux z_max‖ ^ 2 + ‖uy z_max‖ ^ 2 ≤ (5 / 10 * L) ^ 2 := by
    have hr := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hu_re_grad.trans hbound_num) 2
    have hi := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hu_im_grad.trans hbound_num) 2
    rw [Real.sq_sqrt (by positivity)] at hr hi
    dsimp only [Function.comp_def] at hr hi
    rw [norm_sq_eq_re_im (ux z_max), norm_sq_eq_re_im (uy z_max)]
    nlinarith
  have hL_tri : L ≤ Real.sqrt (‖ux z_max‖ ^ 2 + ‖uy z_max‖ ^ 2) + Real.sqrt (Ax z_max ^ 2 + Ay z_max ^ 2) := by
    have hx_le : ‖covX U z_max‖ ≤ ‖ux z_max‖ + |Ax z_max| := by
      have h1 : ‖covX U z_max + Complex.I * (Ax z_max : ℂ) * U.1 z_max‖ = ‖ux z_max‖ := by
        dsimp only [ux]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2 := norm_sub_le (covX U z_max + Complex.I * (Ax z_max : ℂ) * U.1 z_max) (Complex.I * (Ax z_max : ℂ) * U.1 z_max)
      rw [add_sub_cancel_right, h1, show ‖Complex.I * (Ax z_max : ℂ) * U.1 z_max‖ = |Ax z_max| * ‖U.1 z_max‖ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]] at h2
      have h3 : |Ax z_max| * ‖U.1 z_max‖ ≤ |Ax z_max| := mul_le_of_le_one_right (abs_nonneg _) (hnorm_le z_max hz_max)
      linarith
    have hy_le : ‖covY U z_max‖ ≤ ‖uy z_max‖ + |Ay z_max| := by
      have h1 : ‖covY U z_max + Complex.I * (Ay z_max : ℂ) * U.1 z_max‖ = ‖uy z_max‖ := by
        dsimp only [uy]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2 := norm_sub_le (covY U z_max + Complex.I * (Ay z_max : ℂ) * U.1 z_max) (Complex.I * (Ay z_max : ℂ) * U.1 z_max)
      rw [add_sub_cancel_right, h1, show ‖Complex.I * (Ay z_max : ℂ) * U.1 z_max‖ = |Ay z_max| * ‖U.1 z_max‖ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]] at h2
      have h3 : |Ay z_max| * ‖U.1 z_max‖ ≤ |Ay z_max| := mul_le_of_le_one_right (abs_nonneg _) (hnorm_le z_max hz_max)
      linarith
    have hsq : L ^ 2 ≤ (Real.sqrt (‖ux z_max‖ ^ 2 + ‖uy z_max‖ ^ 2) + Real.sqrt (Ax z_max ^ 2 + Ay z_max ^ 2)) ^ 2 := by
      have hL2 : L ^ 2 = ‖covX U z_max‖ ^ 2 + ‖covY U z_max‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hcs := cs_two_nonneg (norm_nonneg (ux z_max)) (norm_nonneg (uy z_max)) (abs_nonneg (Ax z_max)) (abs_nonneg (Ay z_max))
      rw [sq_abs, sq_abs] at hcs
      rw [hL2]
      calc ‖covX U z_max‖ ^ 2 + ‖covY U z_max‖ ^ 2
          ≤ (‖ux z_max‖ + |Ax z_max|) ^ 2 + (‖uy z_max‖ + |Ay z_max|) ^ 2 := by
              nlinarith [norm_nonneg (covX U z_max), norm_nonneg (covY U z_max)]
        _ = (‖ux z_max‖ ^ 2 + ‖uy z_max‖ ^ 2) + (Ax z_max ^ 2 + Ay z_max ^ 2) +
              2 * (‖ux z_max‖ * |Ax z_max| + ‖uy z_max‖ * |Ay z_max|) := by rw [← sq_abs (Ax z_max), ← sq_abs (Ay z_max)]; ring
        _ ≤ _ := by
              rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have huxy_le : Real.sqrt (‖ux z_max‖ ^ 2 + ‖uy z_max‖ ^ 2) ≤ 5 / 10 * L :=
    (Real.sqrt_le_iff).2 ⟨by positivity, huxy_sq⟩
  linarith [hAc_bd z_max hz_max]

private lemma qStar_l2_le {K : ℝ} {z₀ : ℂ} {q : ℂ → ℝ}
    (hK : (10 : ℝ) ^ 16 ≤ K) (hz₀ : z₀ ∈ closure unitDisk)
    (hq_c : Continuous q) :
    let ρ := 1 / (8000 * K)
    let qStar : ℂ → ℝ := fun w => if ‖w‖ ≤ 1 then q w else q (kelvin w)
    ∫ w in ball z₀ (2 * ρ), qStar w ^ 2 ≤ 4 * ∫ w in unitDisk ∩ ball z₀ (1 / K), q w ^ 2 := by
  intro ρ qStar
  have hρ0 : 0 < ρ := by positivity
  have hρ_le : 2 * ρ ≤ 1 / 4 := by
    dsimp only [ρ]; rw [show 2 * (1 / (8000 * K)) = 1 / (4000 * K) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hqS_c : ContinuousOn qStar (closedBall z₀ (2 * ρ)) :=
    (kelvin_ext_continuousOn hq_c.continuousOn).mono fun w hw => by
      rw [mem_closedBall_zero_iff]
      have hz1 : ‖z₀‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz₀
      have hd : ‖w - z₀‖ ≤ 2 * ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
      calc ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
        _ ≤ 3 := by linarith
  have hqS_int : IntegrableOn (fun w => qStar w ^ 2) (ball z₀ (2 * ρ)) volume :=
    ((hqS_c.pow 2).integrableOn_compact (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall
  have h1 : ∫ w in ball z₀ (2 * ρ) ∩ unitDisk, qStar w ^ 2 ≤ ∫ w in unitDisk ∩ ball z₀ (1 / K), q w ^ 2 := by
    have hsub : ball z₀ (2 * ρ) ∩ unitDisk ⊆ unitDisk ∩ ball z₀ (1 / K) := fun w ⟨hb, hd⟩ =>
      ⟨hd, ball_subset_ball (by dsimp only [ρ]; field_simp [show K ≠ 0 by linarith]; norm_num) hb⟩
    rw [setIntegral_congr_fun (measurableSet_ball.inter unitDisk_isOpen.measurableSet) fun w hw => by
      rw [show qStar w = q w from ite_eq_left (by simpa [unitDisk, mem_ball_zero_iff] using hw.2 : ‖w‖ < 1).le]]
    exact setIntegral_mono_set
      ((hq_c.pow 2).continuousOn.integrableOn_compact unitDisk_isCompact_closure |>.mono_set
        (inter_subset_left.trans subset_closure))
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hw => hsub hw)
  have h2 : ∫ w in ball z₀ (2 * ρ) \ closure unitDisk, qStar w ^ 2 ≤
      3 * ∫ w in unitDisk ∩ ball z₀ (1 / K), q w ^ 2 := by
    set S : Set ℂ := {u ∈ unitDisk ∩ ball z₀ (1 / K) | 4 / 5 ≤ ‖u‖}
    have hS_meas : MeasurableSet S :=
      (unitDisk_isOpen.measurableSet.inter measurableSet_ball).inter
        (isClosed_le continuous_const continuous_norm).measurableSet
    have hS_ne : ∀ u ∈ S, u ≠ 0 := fun u hu h0 => by
      have : 4 / 5 ≤ ‖u‖ := hu.2; rw [h0, norm_zero] at this; norm_num at this
    have hsub_im : ball z₀ (2 * ρ) \ closure unitDisk ⊆ kelvin '' S := fun w ⟨hwb, hwn⟩ => by
      have hw1 : 1 < ‖w‖ := by simpa [unitDisk_closure, mem_closedBall_zero_iff, not_le] using hwn
      have hz01 : ‖z₀‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz₀
      have hwd : ‖w - z₀‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hwb
      refine ⟨kelvin w, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [unitDisk, mem_ball_zero_iff, kelvin_norm]; exact inv_lt_one_of_one_lt₀ hw1
      · rw [mem_ball, dist_eq_norm]
        have hku_w : ‖kelvin w - w‖ ≤ 2 * (‖w‖ - 1) := by
          have heq : kelvin w = ((‖w‖ ^ 2)⁻¹ : ℝ) • w := by
            unfold kelvin
            have hprod : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hcw : starRingEnd ℂ w ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).2
              (fun h => by rw [h, norm_zero] at hw1; linarith)
            rw [Complex.real_smul]; apply mul_left_cancel₀ hcw; field_simp [hcw]
            rw [show starRingEnd ℂ w * ((1 / ‖w‖ ^ 2 : ℝ) : ℂ) * w = ((1 / ‖w‖ ^ 2 : ℝ) : ℂ) * (w * starRingEnd ℂ w) by ring, hprod]
            push_cast; field_simp [show ‖w‖ ≠ 0 by linarith]
          have hval : ‖kelvin w - w‖ = (‖w‖ ^ 2 - 1) / ‖w‖ := by
            rw [heq, show ((‖w‖ ^ 2)⁻¹ : ℝ) • w - w = -((1 - (‖w‖ ^ 2)⁻¹ : ℝ) • w) by rw [sub_smul, one_smul]; abel,
                norm_neg, norm_smul, Real.norm_of_nonneg (by
                  have : (‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith); linarith)]
            field_simp [show ‖w‖ ≠ 0 by linarith]
          rw [hval, div_le_iff₀ (by linarith)]
          nlinarith
        have hdiff_r : ‖w‖ - 1 ≤ ‖w - z₀‖ := by linarith [norm_sub_norm_le w z₀]
        calc ‖kelvin w - z₀‖ = ‖(kelvin w - w) + (w - z₀)‖ := by ring_nf
          _ ≤ ‖kelvin w - w‖ + ‖w - z₀‖ := norm_add_le _ _
          _ < 6 * ρ := by linarith
          _ ≤ 1 / K := by dsimp only [ρ]; field_simp [show K ≠ 0 by linarith]; norm_num
      · rw [kelvin_norm, show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by linarith) (calc ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
          _ ≤ 5 / 4 := by linarith)
      · unfold kelvin; rw [map_div₀, map_one, Complex.conj_conj, one_div_one_div]
    have hkel_inj : InjOn kelvin S := fun u₁ _ u₂ _ h => by
      have : kelvin (kelvin u₁) = kelvin (kelvin u₂) := congrArg kelvin h
      simpa [kelvin] using this
    have hqS_u : ∀ u ∈ S, |(fderiv ℝ kelvin u).det| • qStar (kelvin u) ^ 2 = ‖u‖⁻¹ ^ 4 * q u ^ 2 := fun u hu => by
      have hu1 : ‖u‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hu.1.1
      have hku : 1 < ‖kelvin u‖ := by rw [kelvin_norm]; exact (one_lt_inv₀ (by linarith [hu.2])).2 hu1
      have hkk : kelvin (kelvin u) = u := by unfold kelvin; rw [map_div₀, map_one, Complex.conj_conj, one_div_one_div]
      rw [(kelvin_abs_det_fderiv (hS_ne u hu)).2, smul_eq_mul, show qStar (kelvin u) = q u from by
        dsimp only [qStar]; rw [ite_eq_right (not_le.2 hku), hkk]]
    have hinv3 : ∀ u ∈ S, ‖u‖⁻¹ ^ 4 ≤ 3 := fun u hu => by
      have h1 : ‖u‖⁻¹ ≤ 5 / 4 := by
        rw [show (5 / 4 : ℝ) = (4 / 5 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hu.2
      calc ‖u‖⁻¹ ^ 4 ≤ (5 / 4 : ℝ) ^ 4 := by gcongr
        _ ≤ 3 := by norm_num
    have hS_i3 : IntegrableOn (fun u => 3 * q u ^ 2) S volume :=
      ((hq_c.pow 2).continuousOn.integrableOn_compact unitDisk_isCompact_closure |>.mono_set
        (show S ⊆ closure unitDisk from fun u hu => subset_closure hu.1.1)).const_mul 3
    have hi_qS_u : IntegrableOn (fun u => |(fderiv ℝ kelvin u).det| • qStar (kelvin u) ^ 2) S volume :=
      hS_i3.mono'
        ((((continuous_norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 (hS_ne u hu)).pow 4).mul
          (hq_c.pow 2).continuousOn).congr hqS_u |>.aestronglyMeasurable hS_meas)
        (by filter_upwards [ae_restrict_mem hS_meas] with u hu
            rw [hqS_u u hu, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (hinv3 u hu) (sq_nonneg _))
    have hchv := integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas
      (fun u hu => (kelvin_abs_det_fderiv (hS_ne u hu)).1.hasFDerivWithinAt) hkel_inj (fun w => qStar w ^ 2)
    have hnn_im : ∫ w in ball z₀ (2 * ρ) \ closure unitDisk, qStar w ^ 2 ≤ ∫ w in kelvin '' S, qStar w ^ 2 := by
      have hi_im : IntegrableOn (fun w => qStar w ^ 2) (kelvin '' S) volume :=
        (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_meas
          (fun u hu => (kelvin_abs_det_fderiv (hS_ne u hu)).1.hasFDerivWithinAt) hkel_inj (fun w => qStar w ^ 2)).2 hi_qS_u
      exact setIntegral_mono_set hi_im (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hw => hsub_im hw)
    rw [hchv] at hnn_im
    have hdom : ∫ u in S, |(fderiv ℝ kelvin u).det| • qStar (kelvin u) ^ 2 ≤ ∫ u in S, 3 * q u ^ 2 :=
      setIntegral_mono_on hi_qS_u hS_i3 hS_meas fun u hu => by
        rw [hqS_u u hu]; exact mul_le_mul_of_nonneg_right (hinv3 u hu) (sq_nonneg _)
    have hS_sub : ∫ u in S, 3 * q u ^ 2 ≤ 3 * ∫ u in unitDisk ∩ ball z₀ (1 / K), q u ^ 2 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
        ((hq_c.pow 2).continuousOn.integrableOn_compact unitDisk_isCompact_closure |>.mono_set
          (inter_subset_left.trans subset_closure))
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hu => hu.1)) (by norm_num)
    exact hnn_im.trans (hdom.trans hS_sub)
  have hs0 : volume (frontier unitDisk) = 0 := by
    rw [unitDisk_frontier]; exact MeasureTheory.Measure.addHaar_sphere volume 0 1
  have heq_a : ∫ w in ball z₀ (2 * ρ), qStar w ^ 2 =
      (∫ w in ball z₀ (2 * ρ) ∩ unitDisk, qStar w ^ 2) +
      (∫ w in ball z₀ (2 * ρ) \ closure unitDisk, qStar w ^ 2) := by
    rw [← setIntegral_union (s := ball z₀ (2 * ρ) ∩ unitDisk) (t := ball z₀ (2 * ρ) \ closure unitDisk)
          (Set.disjoint_left.2 fun _ h1 h2 => h2.2 (subset_closure h1.2))
          (measurableSet_ball.diff isClosed_closure.measurableSet)
          (hqS_int.mono_set inter_subset_left) (hqS_int.mono_set sdiff_subset)]
    refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun w hw => ?_) hs0
      have ⟨hwb, hnot⟩ := hw
      rw [mem_union] at hnot; push Not at hnot
      exact ⟨by by_contra hn; exact hnot.2 ⟨hwb, hn⟩, fun h => hnot.1 ⟨hwb, by rwa [unitDisk_isOpen.interior_eq] at h⟩⟩
    · exact measure_mono_null (fun w hw => False.elim (hw.1.elim (fun h => hw.2 h.1) (fun h => hw.2 h.1))) measure_empty
  linarith

/-- Clearing-out theorem: if ‖U.1 z₀‖ < 1/2 at z₀ ∈ closure unitDisk, then the potential energy
    in unitDisk ∩ ball z₀ (1 / K) is at least 1 / 10^14. -/
theorem clearing_out {K h : ℝ} {U : Field}
    (hK : (10 : ℝ) ^ 16 ≤ K) (hh : 0 < h) (hhK : h ^ 4 ≤ K) (hmin : minimF K h U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ closure unitDisk) (hlow : ‖U.1 z₀‖ < 1 / 2) :
    (1 : ℝ) / 10 ^ 14 ≤ ∫ w in unitDisk ∩ ball z₀ (1 / K), K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 8 := by
  have hU := hmin.1
  have hnorm_le : ∀ w ∈ closure unitDisk, ‖U.1 w‖ ≤ 1 := minim_norm_le_one (by linarith) hmin
  have hcov_le : ∀ w ∈ closure unitDisk, Real.sqrt (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2) ≤ 1000 * K :=
    minim_covGrad_le hK hh hhK hmin
  set q : ℂ → ℝ := fun w => 1 - ‖U.1 w‖ ^ 2
  set qx : ℂ → ℝ := fun w => -2 * (covX U w * starRingEnd ℂ (U.1 w)).re
  set qy : ℂ → ℝ := fun w => -2 * (covY U w * starRingEnd ℂ (U.1 w)).re
  set qL : ℂ → ℝ := fun w => -2 * (‖covX U w‖ ^ 2 + ‖covY U w‖ ^ 2 + K ^ 2 / 2 * (‖U.1 w‖ ^ 2 - 1) * ‖U.1 w‖ ^ 2)
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_const.sub (contDiff_top_normSq hU.1)
  have hqx_eq : ∀ w : ℂ, dx q w = qx w := fun w => by
    have hd : DifferentiableAt ℝ U.1 w := (hU.1.differentiable (by simp)).differentiableAt
    have hre : DifferentiableAt ℝ (fun z => (U.1 z).re) w := Complex.reCLM.differentiableAt.comp w hd
    have him : DifferentiableAt ℝ (fun z => (U.1 z).im) w := Complex.imCLM.differentiableAt.comp w hd
    unfold q qx
    rw [show (fun z => 1 - ‖U.1 z‖ ^ 2) = fun z => 1 - ((U.1 z).re * (U.1 z).re + (U.1 z).im * (U.1 z).im) from
        funext fun z => by rw [norm_sq_eq_re_im, sq, sq],
        show dx (fun z => 1 - ((U.1 z).re * (U.1 z).re + (U.1 z).im * (U.1 z).im)) w =
          -dx (fun z => (U.1 z).re * (U.1 z).re + (U.1 z).im * (U.1 z).im) w by
          unfold dx; exact deriv_const_sub 1,
        dx_add (f := fun z => (U.1 z).re * (U.1 z).re) (g := fun z => (U.1 z).im * (U.1 z).im) (hre.mul hre) (him.mul him),
        dx_mul hre hre, dx_mul him him]
    unfold covX
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      ← dxC_re hd, ← dxC_im hd]
    unfold dxC; ring
  have hqy_eq : ∀ w : ℂ, dy q w = qy w := fun w => by
    have hd : DifferentiableAt ℝ U.1 w := (hU.1.differentiable (by simp)).differentiableAt
    have hre : DifferentiableAt ℝ (fun z => (U.1 z).re) w := Complex.reCLM.differentiableAt.comp w hd
    have him : DifferentiableAt ℝ (fun z => (U.1 z).im) w := Complex.imCLM.differentiableAt.comp w hd
    unfold q qy
    rw [show (fun z => 1 - ‖U.1 z‖ ^ 2) = fun z => 1 - ((U.1 z).re * (U.1 z).re + (U.1 z).im * (U.1 z).im) from
        funext fun z => by rw [norm_sq_eq_re_im, sq, sq],
        show dy (fun z => 1 - ((U.1 z).re * (U.1 z).re + (U.1 z).im * (U.1 z).im)) w =
          -dy (fun z => (U.1 z).re * (U.1 z).re + (U.1 z).im * (U.1 z).im) w by
          unfold dy; exact deriv_const_sub 1,
        dy_add (f := fun z => (U.1 z).re * (U.1 z).re) (g := fun z => (U.1 z).im * (U.1 z).im) (hre.mul hre) (him.mul him),
        dy_mul hre hre, dy_mul him him]
    unfold covY
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      ← dyC_re hd, ← dyC_im hd]
    unfold dyC; ring
  have hqL_eq : ∀ w ∈ unitDisk, lap q w = qL w := fun w hw => by
    have hp := normSq_pde hmin w hw
    have hxx : dx (dx q) w = -dx (dx (fun z => ‖U.1 z‖ ^ 2)) w := by
      have : dx q = fun z => -dx (fun u => ‖U.1 u‖ ^ 2) z := funext fun z => by unfold q dx; exact deriv_const_sub 1
      rw [this]; unfold dx; exact deriv.neg
    have hyy : dy (dy q) w = -dy (dy (fun z => ‖U.1 z‖ ^ 2)) w := by
      have : dy q = fun z => -dy (fun u => ‖U.1 u‖ ^ 2) z := funext fun z => by unfold q dy; exact deriv_const_sub 1
      rw [this]; unfold dy; exact deriv.neg
    unfold lap qL; rw [hxx, hyy]; linarith
  have hbdry : ∀ w ∈ frontier unitDisk, w.re * qx w + w.im * qy w = 0 := fun w hw => by
    have hc := cov_bdry_eq hmin w hw
    have hre := congrArg (fun z : ℂ => (z * starRingEnd ℂ (U.1 w)).re) hc
    simp only [zero_mul, Complex.zero_re, add_mul, Complex.add_re, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hre
    unfold qx qy; simp only [Complex.mul_re]; linarith
  set ρ := 1 / (8000 * K)
  have hρ0 : 0 < ρ := by positivity
  have hρ8 : ρ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hrep := green_repr_kelvin_ball hz₀ hρ0 hρ8 (mem_ball_self (by linarith))
    (hq_cd.of_le (by simp)).contDiffOn hq_cd.continuous.continuousOn
    ((continuous_const.mul (Complex.continuous_re.comp ((cont_covX hU).mul (Complex.continuous_conj.comp hU.1.continuous)))).continuousOn)
    ((continuous_const.mul (Complex.continuous_re.comp ((cont_covY hU).mul (Complex.continuous_conj.comp hU.1.continuous)))).continuousOn)
    ((continuous_const.mul ((((cont_covX hU).norm.pow 2).add ((cont_covY hU).norm.pow 2)).add
      ((continuous_const.mul ((hU.1.continuous.norm.pow 2).sub continuous_const)).mul (hU.1.continuous.norm.pow 2)))).continuousOn)
    (fun w _ => hqx_eq w) (fun w _ => hqy_eq w) hqL_eq hbdry
  set qStar := fun w : ℂ => if ‖w‖ ≤ 1 then q w else q (kelvin w)
  set lapStar := fun w : ℂ => if ‖w‖ ≤ 1 then qL w else ‖w‖⁻¹ ^ 4 * qL (kelvin w)
  set η := bumpC2 z₀ ρ
  have hqz₀ : 3 / 4 < q z₀ := by unfold q; nlinarith [norm_nonneg (U.1 z₀)]
  have hqS_z₀ : qStar z₀ = q z₀ := ite_eq_left (by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz₀)
  dsimp only at hrep
  rw [hqS_z₀] at hrep
  have hnegL_le : ∀ w : ℂ, -lapStar w ≤ 2 * (1000 * K) ^ 2 := fun w => by
    have hpt : ∀ u ∈ closure unitDisk, -qL u ≤ 2 * (1000 * K) ^ 2 := fun u hu => by
      have hc := hcov_le u hu
      have hsq : ‖covX U u‖ ^ 2 + ‖covY U u‖ ^ 2 ≤ (1000 * K) ^ 2 :=
        calc ‖covX U u‖ ^ 2 + ‖covY U u‖ ^ 2
            = Real.sqrt (‖covX U u‖ ^ 2 + ‖covY U u‖ ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ (1000 * K) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
      have hnu : ‖U.1 u‖ ^ 2 ≤ 1 := by have := hnorm_le u hu; nlinarith [norm_nonneg (U.1 u)]
      have hpot : K ^ 2 / 2 * (‖U.1 u‖ ^ 2 - 1) * ‖U.1 u‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (sq_nonneg _)
      unfold qL; linarith
    dsimp only [lapStar]; split_ifs with hle
    · exact hpt w (by rw [unitDisk_closure, mem_closedBall_zero_iff]; exact hle)
    · have hw1 : 1 < ‖w‖ := not_le.1 hle
      have hkw : kelvin w ∈ closure unitDisk := by
        rw [unitDisk_closure, mem_closedBall_zero_iff, kelvin_norm]; exact inv_le_one_of_one_le₀ hw1.le
      rw [show -(‖w‖⁻¹ ^ 4 * qL (kelvin w)) = ‖w‖⁻¹ ^ 4 * (-qL (kelvin w)) by ring]
      calc ‖w‖⁻¹ ^ 4 * (-qL (kelvin w)) ≤ 1 ^ 4 * (2 * (1000 * K) ^ 2) := by
            have h1 : ‖w‖⁻¹ ^ 4 ≤ 1 ^ 4 := by gcongr; exact inv_le_one_of_one_le₀ hw1.le
            by_cases hnn : 0 ≤ -qL (kelvin w)
            · exact mul_le_mul h1 (hpt _ hkw) hnn (by positivity)
            · push Not at hnn; exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnn.le).trans (by positivity)
        _ = 2 * (1000 * K) ^ 2 := by norm_num
  have hlog_int := integral_log_div_ball (r := 2 * ρ) (by positivity)
  have hI1_le : ∫ w in ball z₀ (2 * ρ), Real.log (2 * ρ / ‖w - z₀‖) * (-(η w * lapStar w)) ≤
      2 * Real.pi * (1 / 16) := by
    have hlog_sh : IntegrableOn (fun w : ℂ => Real.log (2 * ρ / ‖w - z₀‖)) (ball z₀ (2 * ρ)) volume ∧
        ∫ w in ball z₀ (2 * ρ), Real.log (2 * ρ / ‖w - z₀‖) = Real.pi * (2 * ρ) ^ 2 / 2 := by
      have hmp := measurePreserving_add_left volume z₀
      have hpre : (fun u : ℂ => z₀ + u) ⁻¹' ball z₀ (2 * ρ) = ball (0 : ℂ) (2 * ρ) := by
        ext u; simp [mem_ball, dist_eq_norm]
      refine ⟨?_, ?_⟩
      · rw [← hmp.integrableOn_comp_preimage (Homeomorph.addLeft z₀).measurableEmbedding, hpre]
        exact hlog_int.1.congr_fun (fun u _ => by simp [add_sub_cancel_left]) measurableSet_ball
      · have he := hmp.setIntegral_preimage_emb (Homeomorph.addLeft z₀).measurableEmbedding
          (fun w : ℂ => Real.log (2 * ρ / ‖w - z₀‖)) (ball z₀ (2 * ρ))
        rw [hpre] at he; rw [← he]; simpa [add_sub_cancel_left] using hlog_int.2
    have hLS_c : ContinuousOn lapStar (closedBall z₀ (2 * ρ)) := by
      have hcb_3 : closedBall z₀ (2 * ρ) ⊆ closedBall (0 : ℂ) 3 := fun w hw => by
        rw [mem_closedBall_zero_iff]
        have hz1 : ‖z₀‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz₀
        have hd : ‖w - z₀‖ ≤ 2 * ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
        calc ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
          _ ≤ 3 := by linarith
      have hqLc : ContinuousOn qL (closure unitDisk) :=
        ((continuous_const.mul ((((cont_covX hU).norm.pow 2).add ((cont_covY hU).norm.pow 2)).add
          ((continuous_const.mul ((hU.1.continuous.norm.pow 2).sub continuous_const)).mul
            (hU.1.continuous.norm.pow 2)))).continuousOn)
      have hLext := kelvin_ext_continuousOn hqLc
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
        dsimp only [lapStar, Pi.mul_apply]; by_cases h1 : ‖w‖ ≤ 1 <;> simp [h1]).mono hcb_3
    obtain ⟨ML, hML⟩ := (isCompact_closedBall z₀ (2 * ρ)).exists_bound_of_continuousOn hLS_c
    have hi_lhs : IntegrableOn (fun w => Real.log (2 * ρ / ‖w - z₀‖) * (-(η w * lapStar w)))
        (ball z₀ (2 * ρ)) volume :=
      (hlog_sh.1.norm.mul_const (max 0 ML)).mono'
        (hlog_sh.1.aestronglyMeasurable.mul
          (((bumpC2_contDiff z₀ ρ).continuous.aestronglyMeasurable.mul
            ((hLS_c.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)).neg))
        (by filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
            rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_nonneg (bumpC2_mem_Icc z₀ ρ w).1]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul (bumpC2_mem_Icc z₀ ρ w).2
                ((by simpa [Real.norm_eq_abs] using hML w (ball_subset_closedBall hw) : |lapStar w| ≤ ML).trans (le_max_right _ _))
                (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (abs_nonneg _))
    have hmono : ∫ w in ball z₀ (2 * ρ), Real.log (2 * ρ / ‖w - z₀‖) * (-(η w * lapStar w)) ≤
        ∫ w in ball z₀ (2 * ρ), Real.log (2 * ρ / ‖w - z₀‖) * (2 * (1000 * K) ^ 2) := by
      refine integral_mono_ae hi_lhs (hlog_sh.1.mul_const _) ?_
      have hne : ∀ᵐ w ∂(volume.restrict (ball z₀ (2 * ρ))), w ≠ z₀ := by
        refine ae_restrict_of_ae ?_; rw [ae_iff]; simp [measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_ball, hne] with w hw hne'
      have hlnn : 0 ≤ Real.log (2 * ρ / ‖w - z₀‖) :=
        Real.log_nonneg ((one_le_div (norm_pos_iff.2 (sub_ne_zero.2 hne'))).2
          (by simpa [mem_ball, dist_eq_norm] using hw : ‖w - z₀‖ < 2 * ρ).le)
      refine mul_le_mul_of_nonneg_left ?_ hlnn
      rw [show -(η w * lapStar w) = η w * (-lapStar w) by ring]
      have hηb := bumpC2_mem_Icc z₀ ρ w
      exact (mul_le_mul_of_nonneg_left (hnegL_le w) hηb.1).trans
        (mul_le_of_le_one_left (by positivity) hηb.2)
    rw [integral_mul_const, hlog_sh.2] at hmono
    refine hmono.trans ?_
    have hval : Real.pi * (2 * ρ) ^ 2 / 2 * (2 * (1000 * K) ^ 2) = Real.pi / 16 := by
      dsimp only [ρ]; field_simp [show K ≠ 0 by linarith]; ring
    rw [hval]; linarith [Real.pi_pos]
  set Kη : ℂ → ℝ := fun w =>
    2 * (((w.re - z₀.re) / ‖w - z₀‖ ^ 2) * dx η w + ((w.im - z₀.im) / ‖w - z₀‖ ^ 2) * dy η w) -
      Real.log (2 * ρ / ‖w - z₀‖) * lap η w
  set I_loc := ∫ w in unitDisk ∩ ball z₀ (1 / K), K ^ 2 * (1 - ‖U.1 w‖ ^ 2) ^ 2 / 8
  have hI_loc_nn : 0 ≤ I_loc :=
    setIntegral_nonneg (unitDisk_isOpen.measurableSet.inter measurableSet_ball) fun _ _ => by positivity
  -- Bound |∫_{ball z₀ (2ρ)} qStar * Kη| by (52 / ρ^2) * √(4π ρ^2) * √(32 / K^2 * I_loc)!
  have hI2_sq : (∫ w in ball z₀ (2 * ρ), qStar w * Kη w) ^ 2 ≤
      (52 / ρ ^ 2) ^ 2 * (4 * Real.pi * ρ ^ 2) * (32 / K ^ 2 * I_loc) := by
    have hη_cd := bumpC2_contDiff z₀ ρ
    have hη_van : ∀ w ∈ ball z₀ ρ, dx η w = 0 ∧ dy η w = 0 ∧ lap η w = 0 := fun w hw => by
      have hev : η =ᶠ[𝓝 w] fun _ => 1 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu =>
          bumpC2_eq_one hρ0 ((by simpa [mem_ball, dist_eq_norm] using hu : ‖u - z₀‖ < ρ).le)
      have hx : dx η =ᶠ[𝓝 w] fun _ => 0 :=
        (eventually_eventually_nhds.2 hev).mono fun u hu => by
          have ht : (fun s : ℝ => η (u + (s : ℂ))) =ᶠ[𝓝 0] fun _ => 1 :=
            (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add u :
              Tendsto (fun s : ℝ => u + (s : ℂ)) (𝓝 0) (𝓝 u)).eventually hu
          unfold dx; rw [ht.deriv_eq]; simp
      have hy : dy η =ᶠ[𝓝 w] fun _ => 0 :=
        (eventually_eventually_nhds.2 hev).mono fun u hu => by
          have ht : (fun s : ℝ => η (u + Complex.I * (s : ℂ))) =ᶠ[𝓝 0] fun _ => 1 :=
            (by simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add u :
              Tendsto (fun s : ℝ => u + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 u)).eventually hu
          unfold dy; rw [ht.deriv_eq]; simp
      have hxx : dx (dx η) w = 0 := by
        have ht : (fun s : ℝ => dx η (w + (s : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
          (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add w :
            Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w)).eventually hx
        change deriv (fun s : ℝ => dx η (w + (s : ℂ))) 0 = 0
        rw [ht.deriv_eq]; simp
      have hyy : dy (dy η) w = 0 := by
        have ht : (fun s : ℝ => dy η (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
          (by simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add w :
            Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w)).eventually hy
        change deriv (fun s : ℝ => dy η (w + Complex.I * (s : ℂ))) 0 = 0
        rw [ht.deriv_eq]; simp
      exact ⟨hx.eq_of_nhds, hy.eq_of_nhds, by unfold lap; rw [hxx, hyy]; norm_num⟩
    have hK_bd : ∀ w ∈ ball z₀ (2 * ρ) \ ball z₀ ρ, |Kη w| ≤ 52 / ρ ^ 2 := fun w hw => by
      have hge : ρ ≤ ‖w - z₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hw.2
      have hlt : ‖w - z₀‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hw.1
      have hwp : 0 < ‖w - z₀‖ := by linarith
      have hη_b := bumpC2_deriv_bounds (z₀ := z₀) hρ0 w
      have hηx_b := hη_b.1; have hηy_b := hη_b.2.1; have hηL_b := hη_b.2.2
      have hfx : |(w.re - z₀.re) / ‖w - z₀‖ ^ 2| ≤ 1 / ρ := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hwp)]
        calc |w.re - z₀.re| / ‖w - z₀‖ ^ 2 ≤ ‖w - z₀‖ / ‖w - z₀‖ ^ 2 :=
              div_le_div_of_nonneg_right (by simpa using Complex.abs_re_le_norm (w - z₀)) (by positivity)
          _ = 1 / ‖w - z₀‖ := by field_simp [hwp.ne']
          _ ≤ 1 / ρ := one_div_le_one_div_of_le hρ0 hge
      have hfy : |(w.im - z₀.im) / ‖w - z₀‖ ^ 2| ≤ 1 / ρ := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hwp)]
        calc |w.im - z₀.im| / ‖w - z₀‖ ^ 2 ≤ ‖w - z₀‖ / ‖w - z₀‖ ^ 2 :=
              div_le_div_of_nonneg_right (by simpa using Complex.abs_im_le_norm (w - z₀)) (by positivity)
          _ = 1 / ‖w - z₀‖ := by field_simp [hwp.ne']
          _ ≤ 1 / ρ := one_div_le_one_div_of_le hρ0 hge
      have hlog_b : |Real.log (2 * ρ / ‖w - z₀‖)| ≤ 1 := by
        have hlo : 1 ≤ 2 * ρ / ‖w - z₀‖ := (one_le_div hwp).2 hlt.le
        have hhi : 2 * ρ / ‖w - z₀‖ ≤ 2 := (div_le_iff₀ hwp).2 (by linarith)
        rw [abs_of_nonneg (Real.log_nonneg hlo)]
        exact (Real.log_le_log (by positivity) hhi).trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      dsimp only [Kη]
      calc _ ≤ |2 * (((w.re - z₀.re) / ‖w - z₀‖ ^ 2) * dx η w + ((w.im - z₀.im) / ‖w - z₀‖ ^ 2) * dy η w)| +
              |Real.log (2 * ρ / ‖w - z₀‖) * lap η w| := abs_sub _ _
        _ ≤ 2 * ((1 / ρ) * (4 / ρ) + (1 / ρ) * (4 / ρ)) + 1 * (36 / ρ ^ 2) := by
              refine add_le_add ?_ (by rw [abs_mul]; exact mul_le_mul hlog_b hηL_b (abs_nonneg _) zero_le_one)
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
                rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul hfx hηx_b (abs_nonneg _) (by positivity))
                  (mul_le_mul hfy hηy_b (abs_nonneg _) (by positivity)))) (by norm_num)
        _ = 52 / ρ ^ 2 := by ring
    have hqS_c : ContinuousOn qStar (closedBall z₀ (2 * ρ)) :=
      (kelvin_ext_continuousOn hq_cd.continuous.continuousOn).mono fun w hw => by
        rw [mem_closedBall_zero_iff]
        have hz1 : ‖z₀‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz₀
        have hd : ‖w - z₀‖ ≤ 2 * ρ := by simpa [mem_closedBall, dist_eq_norm] using hw
        calc ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
          _ ≤ 3 := by linarith
    have hqS_int : IntegrableOn (fun w => qStar w ^ 2) (ball z₀ (2 * ρ)) volume :=
      ((hqS_c.pow 2).integrableOn_compact (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall
    -- Bound ∫_{ball z₀ (2ρ)} qStar^2 ≤ 4 * ∫_{unitDisk ∩ ball z₀ (1/K)} q^2 = 32 / K^2 * I_loc!
    have hqS_l2 : ∫ w in ball z₀ (2 * ρ), qStar w ^ 2 ≤ 32 / K ^ 2 * I_loc := by
      have hsum : ∫ w in ball z₀ (2 * ρ), qStar w ^ 2 ≤
          4 * ∫ w in unitDisk ∩ ball z₀ (1 / K), q w ^ 2 :=
        qStar_l2_le hK hz₀ hq_cd.continuous
      have hq_to_I : ∫ w in unitDisk ∩ ball z₀ (1 / K), q w ^ 2 = 8 / K ^ 2 * I_loc := by
        dsimp only [I_loc]; rw [← integral_const_mul]; congr 1; funext w; dsimp only [q]
        field_simp [show K ≠ 0 by linarith]
      rw [hq_to_I] at hsum
      calc ∫ w in ball z₀ (2 * ρ), qStar w ^ 2 ≤ 4 * (8 / K ^ 2 * I_loc) := hsum
        _ = 32 / K ^ 2 * I_loc := by ring
    have hrest : ∫ w in ball z₀ (2 * ρ), qStar w * Kη w =
        ∫ w in ball z₀ (2 * ρ) \ ball z₀ ρ, qStar w * Kη w := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator (measurableSet_ball.diff measurableSet_ball)]
      congr 1; funext w
      by_cases hw : w ∈ ball z₀ (2 * ρ)
      · by_cases hin : w ∈ ball z₀ ρ
        · obtain ⟨h1, h2, h3⟩ := hη_van w hin
          rw [indicator_of_mem hw, indicator_of_notMem (show w ∉ ball z₀ (2 * ρ) \ ball z₀ ρ from fun h => h.2 hin)]
          dsimp only [Kη]; simp [h1, h2, h3]
        · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ ball z₀ (2 * ρ) \ ball z₀ ρ from ⟨hw, hin⟩)]
      · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ ball z₀ (2 * ρ) \ ball z₀ ρ from fun h => hw h.1)]
    rw [hrest]
    have hfin_a : IsFiniteMeasure (volume.restrict (ball z₀ (2 * ρ) \ ball z₀ ρ)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono (sdiff_subset.trans ball_subset_closedBall))
            (isCompact_closedBall z₀ (2 * ρ)).measure_lt_top⟩
    have hi_qK : IntegrableOn (fun w => qStar w * Kη w) (ball z₀ (2 * ρ) \ ball z₀ ρ) volume := by
      have hK_c : ContinuousOn Kη (closedBall z₀ (2 * ρ) \ ball z₀ ρ) := fun w hw => by
        have hge : ρ ≤ ‖w - z₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hw.2
        have hpos : 0 < ‖w - z₀‖ := by linarith
        have huc : Continuous (fun v : ℂ => v - z₀) := continuous_id.sub continuous_const
        exact ((continuousAt_const.mul
          ((((Complex.continuous_re.comp huc).continuousAt.div (huc.norm.pow 2).continuousAt (sq_pos_of_pos hpos).ne').mul
              (contDiff_dx (n := 1) hη_cd).continuous.continuousAt).add
           (((Complex.continuous_im.comp huc).continuousAt.div (huc.norm.pow 2).continuousAt (sq_pos_of_pos hpos).ne').mul
              (contDiff_dy (n := 1) hη_cd).continuous.continuousAt))).sub
          (((continuousAt_const.div huc.norm.continuousAt hpos.ne').log (div_ne_zero (by positivity) hpos.ne')).mul
            ((contDiff_dx (n := 0) (contDiff_dx (n := 1) hη_cd)).continuous.add
              (contDiff_dy (n := 0) (contDiff_dy (n := 1) hη_cd)).continuous).continuousAt)).continuousWithinAt
      refine (((hqS_c.mono sdiff_subset).integrableOn_compact ((isCompact_closedBall z₀ (2 * ρ)).diff isOpen_ball)).mono_set
        (sdiff_subset_sdiff_left ball_subset_closedBall)).norm.mul_const (52 / ρ ^ 2) |>.mono' ?_ ?_
      · exact ((hqS_c.mono (sdiff_subset.trans ball_subset_closedBall)).aestronglyMeasurable
          (measurableSet_ball.diff measurableSet_ball)).mul
          ((hK_c.mono (sdiff_subset_sdiff_left ball_subset_closedBall)).aestronglyMeasurable
            (measurableSet_ball.diff measurableSet_ball))
      · filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with w hw
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hK_bd w hw) (abs_nonneg _)
    -- Cauchy-Schwarz via |∫ qStar * Kη| ≤ (52 / ρ^2) * ∫ |qStar| ≤ (52 / ρ^2) * √(vol) * √(∫ qStar^2)
    have hcs1 : |∫ w in ball z₀ (2 * ρ) \ ball z₀ ρ, qStar w * Kη w| ≤
        (52 / ρ ^ 2) * ∫ w in ball z₀ (2 * ρ), |qStar w| := by
      calc |∫ w in ball z₀ (2 * ρ) \ ball z₀ ρ, qStar w * Kη w|
          ≤ ∫ w in ball z₀ (2 * ρ) \ ball z₀ ρ, |qStar w * Kη w| := abs_integral_le_integral_abs
        _ ≤ ∫ w in ball z₀ (2 * ρ) \ ball z₀ ρ, (52 / ρ ^ 2) * |qStar w| :=
              setIntegral_mono_on hi_qK.abs
                ((((hqS_c.integrableOn_compact (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall).mono_set sdiff_subset).abs.const_mul _)
                (measurableSet_ball.diff measurableSet_ball) fun w hw => by
                  rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hK_bd w hw) (abs_nonneg _)
        _ = (52 / ρ ^ 2) * ∫ w in ball z₀ (2 * ρ) \ ball z₀ ρ, |qStar w| := integral_const_mul _ _
        _ ≤ (52 / ρ ^ 2) * ∫ w in ball z₀ (2 * ρ), |qStar w| :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set
                ((hqS_c.integrableOn_compact (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall).abs
                (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ hw => sdiff_subset hw)) (by positivity)
    have hcs2 : (∫ w in ball z₀ (2 * ρ), |qStar w|) ^ 2 ≤
        volume.real (ball z₀ (2 * ρ)) * ∫ w in ball z₀ (2 * ρ), qStar w ^ 2 := by
      set V := volume.real (ball z₀ (2 * ρ))
      set I := ∫ w in ball z₀ (2 * ρ), |qStar w|
      have hV_pos : 0 < V := by
        dsimp only [V]; rw [volume_real_ball z₀ (by positivity)]; positivity
      have hfin_b : IsFiniteMeasure (volume.restrict (ball z₀ (2 * ρ))) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) (isCompact_closedBall z₀ (2 * ρ)).measure_lt_top⟩
      have hi_abs : IntegrableOn (fun w => |qStar w|) (ball z₀ (2 * ρ)) volume :=
        ((hqS_c.integrableOn_compact (μ := volume) (isCompact_closedBall z₀ (2 * ρ))).mono_set ball_subset_closedBall).abs
      have hnn : 0 ≤ ∫ w in ball z₀ (2 * ρ), (|qStar w| - I / V) ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
      have hexp : ∫ w in ball z₀ (2 * ρ), (|qStar w| - I / V) ^ 2 =
          (∫ w in ball z₀ (2 * ρ), qStar w ^ 2) - 2 * (I / V) * I + (I / V) ^ 2 * V := by
        have hi_sub : IntegrableOn (fun w => qStar w ^ 2 - 2 * (I / V) * |qStar w|) (ball z₀ (2 * ρ)) volume :=
          hqS_int.sub (hi_abs.const_mul (2 * (I / V)))
        rw [show (fun w => (|qStar w| - I / V) ^ 2) = fun w => (qStar w ^ 2 - 2 * (I / V) * |qStar w|) + (I / V) ^ 2 from
              funext fun w => by rw [sub_sq, sq_abs]; ring,
            integral_add (f := fun w => qStar w ^ 2 - 2 * (I / V) * |qStar w|) (g := fun _ => (I / V) ^ 2)
              hi_sub (integrable_const _),
            integral_sub (f := fun w => qStar w ^ 2) (g := fun w => 2 * (I / V) * |qStar w|)
              hqS_int (hi_abs.const_mul (2 * (I / V))),
            integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm V]
      rw [hexp] at hnn
      have : V * ((∫ w in ball z₀ (2 * ρ), qStar w ^ 2) - 2 * (I / V) * I + (I / V) ^ 2 * V) =
          V * (∫ w in ball z₀ (2 * ρ), qStar w ^ 2) - I ^ 2 := by field_simp [hV_pos.ne']; ring
      nlinarith
    have hvol_b : volume.real (ball z₀ (2 * ρ)) = 4 * Real.pi * ρ ^ 2 := by
      rw [volume_real_ball z₀ (by positivity)]; ring
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hcs1 2
    rw [sq_abs, mul_pow] at hsq1
    calc (∫ w in ball z₀ (2 * ρ) \ ball z₀ ρ, qStar w * Kη w) ^ 2
        ≤ (52 / ρ ^ 2) ^ 2 * (∫ w in ball z₀ (2 * ρ), |qStar w|) ^ 2 := hsq1
      _ ≤ (52 / ρ ^ 2) ^ 2 * (4 * Real.pi * ρ ^ 2 * (32 / K ^ 2 * I_loc)) := by
            rw [hvol_b] at hcs2
            exact mul_le_mul_of_nonneg_left (hcs2.trans (mul_le_mul_of_nonneg_left hqS_l2 (by positivity))) (by positivity)
      _ = (52 / ρ ^ 2) ^ 2 * (4 * Real.pi * ρ ^ 2) * (32 / K ^ 2 * I_loc) := by ring
  -- Combine hrep, hI1_le, and hI2_sq!
  have hI2_lb : 2 * Real.pi * (11 / 16) ≤ |∫ w in ball z₀ (2 * ρ), qStar w * Kη w| := by
    have hq_mul : 2 * Real.pi * (3 / 4) < 2 * Real.pi * q z₀ :=
      mul_lt_mul_of_pos_left hqz₀ (by positivity)
    have hrep' : 2 * Real.pi * q z₀ =
        (∫ w in ball z₀ (2 * ρ), Real.log (2 * ρ / ‖w - z₀‖) * (-(η w * lapStar w))) -
        (∫ w in ball z₀ (2 * ρ), qStar w * Kη w) := hrep
    have : 2 * Real.pi * (11 / 16) ≤ -(∫ w in ball z₀ (2 * ρ), qStar w * Kη w) := by
      linarith [hrep', hI1_le, hq_mul]
    exact this.trans (neg_le_abs _)
  have hsq_lb := pow_le_pow_left₀ (by positivity) hI2_lb 2
  rw [sq_abs] at hsq_lb
  have hcomb := hsq_lb.trans hI2_sq
  have hsimp : (52 / ρ ^ 2) ^ 2 * (4 * Real.pi * ρ ^ 2) * (32 / K ^ 2 * I_loc) =
      4 * Real.pi ^ 2 * (52 ^ 2 * 8000 ^ 2 * 32 / Real.pi) * I_loc := by
    dsimp only [ρ]; field_simp [Real.pi_ne_zero, show K ≠ 0 by linarith]
  rw [hsimp] at hcomb
  have h4pi2 : 0 < 4 * Real.pi ^ 2 := by positivity
  have hdiv : (11 / 16 : ℝ) ^ 2 ≤ (52 ^ 2 * 8000 ^ 2 * 32 / Real.pi) * I_loc :=
    le_of_mul_le_mul_left (by linarith [hcomb]) h4pi2
  have hpi_bd : 52 ^ 2 * 8000 ^ 2 * 32 / Real.pi ≤ 52 ^ 2 * 8000 ^ 2 * 32 / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
  have hdiv2 : (11 / 16 : ℝ) ^ 2 ≤ (52 ^ 2 * 8000 ^ 2 * 32 / 3) * I_loc :=
    hdiv.trans (mul_le_mul_of_nonneg_right hpi_bd hI_loc_nn)
  linarith

end SingleWellRefute
