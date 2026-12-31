import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszRigidity
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bBlowupPotential
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3cContactAndBound

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal CompactlySupported
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bBlowupPotential
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3cContactAndBound

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3cBlowupRigidity

/-! ### 3. Blow-Up Weak Fractional-Laplacian Equation (§7) and Contact Rigidity Contradiction (§8) -/

/-- Helper: `1 ≤ stereoWeight h u`. -/
private lemma one_le_stereoWeight_rig {d : ℕ} (h : ℝ) (u : Ed d) : 1 ≤ stereoWeight h u := by
  unfold stereoWeight
  have hnn : 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 := by positivity
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) := Real.sqrt_le_sqrt (by linarith)

/-- Helper: translated Euclidean ball integrability of `‖u - w‖^(-s)`. -/
private lemma integrableOn_norm_sub_rpow_ball_rig {d : ℕ} {s : ℝ}
    (hsd : s < (d : ℝ)) {r : ℝ} (hr : 0 < r) (w : Ed d) :
    IntegrableOn (fun u : Ed d => ‖u - w‖ ^ (-s)) (Metric.ball w r) volume := by
  have heq_ind : ((Metric.ball (0 : Ed d) r).indicator fun v : Ed d => ‖v‖ ^ (-s)) ∘
      (fun u : Ed d => u - w) =
      (Metric.ball w r).indicator (fun u : Ed d => ‖u - w‖ ^ (-s)) := by
    ext u
    by_cases hu : ‖u - w‖ < r
    · have h1 : u - w ∈ Metric.ball (0 : Ed d) r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have h2 : u ∈ Metric.ball w r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      simp [h1, h2]
    · have h1 : u - w ∉ Metric.ball (0 : Ed d) r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have h2 : u ∉ Metric.ball w r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      simp [h1, h2]
  have h0 : Integrable ((Metric.ball (0 : Ed d) r).indicator fun v : Ed d => ‖v‖ ^ (-s)) volume :=
    (Part3aFracOp.integrableOn_norm_rpow_ball (d := d) (p := s) hsd hr).integrable_indicator measurableSet_ball
  have hcomp := ((measurePreserving_sub_right volume w).integrable_comp_emb
    (measurableEmbedding_subRight w)).mpr h0
  rw [heq_ind] at hcomp
  exact (integrable_indicator_iff measurableSet_ball).mp hcomp

/-- Helper: `Fpot` composed with `stereoS` is integrable on `ball 0 T`. -/
private lemma Fpot_stereo_integrableOn_ball {d : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s) (n : ℕ) {T : ℝ} (hT_pos : 0 < T) :
    let h := hAnom d (B.N n) (B.x n)
    let U := tangentFrame (B.z n)
    let hU := tangentFrame_ortho (B.z n)
    IntegrableOn (fun u : Ed d =>
      Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u))
      (Metric.ball (0 : Ed d) T) volume := by
  intro h U hU
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  have hterm_int : ∀ i : Fin (B.N n),
      IntegrableOn (fun u : Ed d => ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s))
        (Metric.ball (0 : Ed d) T) volume := fun i => by
    set wi := blowupPt B n i
    have hbw_T_bd : ∀ u ∈ Metric.ball (0 : Ed d) T,
        ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) ≤
          (h⁻¹ * (stereoWeight h wi * Real.sqrt (1 + h ^ 2 * T ^ 2 / 4))) ^ s * ‖u - wi‖ ^ (-s) := by
      intro u hu
      have huT : ‖u‖ < T := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hu_sq : ‖u‖ ^ 2 ≤ T ^ 2 := by nlinarith [norm_nonneg u]
      have hch := stereo_chord_dist (B.z n) U hU hh u wi
      have hst_i : stereo (B.z n) U h wi = (B.x n i : Amb d) :=
        stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
      rw [hst_i] at hch
      have hdist : ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ =
          h * ‖u - wi‖ / (stereoWeight h u * stereoWeight h wi) := by
        have hd1 := (div_eq_iff hh.ne').mp hch; rw [hd1]; ring
      have hbw_u : stereoWeight h u ≤ Real.sqrt (1 + h ^ 2 * T ^ 2 / 4) := by
        unfold stereoWeight; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
      rw [hdist, Real.div_rpow (mul_nonneg hh.le (norm_nonneg _))
          (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le,
        Real.mul_rpow hh.le (norm_nonneg _),
        Real.rpow_neg (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le,
        div_inv_eq_mul, Real.rpow_neg hh.le]
      have h1 : (h⁻¹) ^ s * ‖u - wi‖ ^ (-s) * (stereoWeight h u * stereoWeight h wi) ^ s =
          (h⁻¹ * (stereoWeight h wi * stereoWeight h u)) ^ s * ‖u - wi‖ ^ (-s) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hh.le) (mul_pos (stereoWeight_pos h wi) (stereoWeight_pos h u)).le,
          mul_comm (stereoWeight h wi) (stereoWeight h u)]; ring
      rw [← Real.inv_rpow hh.le, h1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.mpr hh.le)
            (mul_pos (stereoWeight_pos h wi) (stereoWeight_pos h u)).le)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbw_u (stereoWeight_pos h wi).le)
            (inv_nonneg.mpr hh.le))
          hs0.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hwi_ball : IntegrableOn (fun u : Ed d => ‖u - wi‖ ^ (-s)) (Metric.ball (0 : Ed d) T) volume := by
      let Rw := T + ‖wi‖ + 1
      have hsub : Metric.ball (0 : Ed d) T ⊆ Metric.ball wi Rw := fun u hu => by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
        have htri : ‖u - wi‖ ≤ ‖u‖ + ‖wi‖ := norm_sub_le u wi
        dsimp [Rw]; linarith
      exact (integrableOn_norm_sub_rpow_ball_rig hsd (by positivity : 0 < Rw) wi).mono_set hsub
    refine (hwi_ball.const_mul
        ((h⁻¹ * (stereoWeight h wi * Real.sqrt (1 + h ^ 2 * T ^ 2 / 4))) ^ s)).mono'
      (((stereo_contDiff (B.z n) U h).continuous.sub continuous_const).norm.measurable.pow_const (-s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hbw_T_bd u hu
  unfold Fpot totalPot
  exact (((integrable_finsetSum Finset.univ fun i _ => hterm_int i).sub
    (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul _).div_const _

/-- Helper: exterior-region tail bound for `LHS_n` in `F_blowup_weak_eq_LHS_lim`. -/
private lemma F_blowup_weak_eq_n_ext_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (_hs_gt : (d : ℝ) - 1 < s) (_hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    (φ : Ed d → ℝ) {Cdec Bφ Rφ Ctail T : ℝ}
    (hCdec : 0 < Cdec) (hBφ_pos : 0 < Bφ) (hRφ_ge1 : 1 ≤ Rφ) (_hCtail : 0 < Ctail)
    (hT4 : 4 ≤ T) (hT2R : 2 * Rφ ≤ T) (n : ℕ)
    (hhT : hAnom d (B.N n) (B.x n) * T ≤ 1) (hh16 : hAnom d (B.N n) (B.x n) ≤ 1 / 16)
    (hLφ_tail : ∀ u : Ed d, 2 * Rφ ≤ ‖u‖ →
      |Part3aFracOp.fracOp d ((d : ℝ) - s) φ u| ≤
        Cdec * Rφ ^ d * Bφ * ‖u‖ ^ (-((d : ℝ) + ((d : ℝ) - s))))
    (htail_int : IntegrableOn (fun y : S d =>
      (‖(y : Amb d) - (B.z n : Amb d)‖ / hAnom d (B.N n) (B.x n)) ^ (-(d : ℝ) - ((d : ℝ) - s)) *
        Fpot s (B.x n) (by have := B.hN n; omega) y)
      {y : S d | (T / 2) * hAnom d (B.N n) (B.x n) ≤ ‖(y : Amb d) - (B.z n : Amb d)‖} (surfMeasure d))
    (htail_bd : hAnom d (B.N n) (B.x n) ^ (-(d : ℝ)) *
      ∫ y in {y : S d | (T / 2) * hAnom d (B.N n) (B.x n) ≤ ‖(y : Amb d) - (B.z n : Amb d)‖},
        (‖(y : Amb d) - (B.z n : Amb d)‖ / hAnom d (B.N n) (B.x n)) ^ (-(d : ℝ) - ((d : ℝ) - s)) *
          Fpot s (B.x n) (by have := B.hN n; omega) y ∂(surfMeasure d) ≤
      Ctail * (T / 2) ^ (-((d : ℝ) - s)))
    (hLHS_int_n : Integrable (fun u : Ed d =>
      (stereoWeight (hAnom d (B.N n) (B.x n)) u) ^ (-s) *
        Fpot s (B.x n) (by have := B.hN n; omega)
          (stereoS (B.z n) (tangentFrame (B.z n)) (tangentFrame_ortho (B.z n))
            (hAnom d (B.N n) (B.x n)) u) *
        Part3aFracOp.fracOp d ((d : ℝ) - s) φ u) volume) :
    let α : ℝ := (d : ℝ) - s
    let h := hAnom d (B.N n) (B.x n)
    let U := tangentFrame (B.z n)
    let hU := tangentFrame_ortho (B.z n)
    |∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
        (stereoWeight h u) ^ (-s) *
          Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u) *
          Part3aFracOp.fracOp d α φ u| ≤
      (Cdec * Rφ ^ d * Bφ) * Ctail * (2 : ℝ) ^ α * T ^ (-α) := by
  intro α h U hU
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  have hT_pos : 0 < T := by linarith
  have hRφ_pos : 0 < Rφ := by linarith
  let Fn : Ed d → ℝ := fun u => Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u)
  let extS : Set (S d) := {y : S d | (T / 2) * h ≤ ‖(y : Amb d) - (B.z n : Amb d)‖}
  have hextS_meas : MeasurableSet extS :=
    measurableSet_le measurable_const (continuous_subtype_val.sub continuous_const).norm.measurable
  let gS : S d → ℝ := extS.indicator (fun y : S d =>
    (‖(y : Amb d) - (B.z n : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
      Fpot s (B.x n) (by have := B.hN n; omega) y)
  have hgS_meas : Measurable gS := by
    refine Measurable.indicator ?_ hextS_meas
    refine (((continuous_subtype_val.sub continuous_const).norm.measurable.div_const h).pow_const _).mul ?_
    unfold Fpot totalPot
    exact (measurable_const.mul ((Finset.measurable_sum _ fun j _ =>
      ((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const (-s))).sub
      measurable_const)).div_const _
  have hgS_int : Integrable gS (surfMeasure d) :=
    (integrable_indicator_iff hextS_meas).mpr htail_int
  have hcov := stereo_change_of_var_integral hd (B.z n) U hU hh hgS_meas hgS_int
  have hbad : volume {u : Ed d | ∃ j : Fin (B.N n), stereoS (B.z n) U hU h u = B.x n j} = 0 := by
    have hsub : {u : Ed d | ∃ j : Fin (B.N n), stereoS (B.z n) U hU h u = B.x n j} ⊆
        ⋃ j : Fin (B.N n), {blowupPt B n j} := by
      intro u ⟨j, hj⟩
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_singleton_iff.mpr ?_⟩
      unfold blowupPt
      have h1 : stereo (B.z n) U h u = (B.x n j : Amb d) := congrArg Subtype.val hj
      rw [← h1, stereoInv_stereo (B.z n) U hU hh u]
    refine le_antisymm ?_ bot_le
    calc volume _ ≤ volume (⋃ j : Fin (B.N n), {blowupPt B n j}) := measure_mono hsub
      _ ≤ ∑ j : Fin (B.N n), volume {blowupPt B n j} := measure_iUnion_fintype_le _ _
      _ = 0 := by simp [Part3aFracOp.volume_singleton_ed (d := d) (by omega)]
  have hae_Fn_nn : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Ed d) T)ᶜ), 0 ≤ Fn u := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    refine le_antisymm ((measure_mono fun u hu => ?_).trans hbad.le) bot_le
    by_contra hne
    exact hu (Fpot_nonneg (by omega) (by have := B.hN n; omega) (B.hmin n) (fun j hj => hne ⟨j, hj⟩))
  have hpt_ext : ∀ᵐ u ∂(volume.restrict (Metric.ball (0 : Ed d) T)ᶜ),
      |(stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u| ≤
      (Cdec * Rφ ^ d * Bφ) * (gS (stereoS (B.z n) U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl, hae_Fn_nn] with u hu hFn0
    have huT : T ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hT_pos huT
    have hch_z := stereo_dist_center (B.z n) U hU hh u
    have hD_ge : T / 2 ≤ ‖u‖ / stereoWeight h u := by
      rw [le_div_iff₀ (stereoWeight_pos h u)]
      have hsq : (T / 2 * stereoWeight h u) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [mul_pow, stereoWeight_sq]
        have h1 : h ^ 2 * T ^ 2 ≤ 1 := by
          have hb := pow_le_pow_left₀ (mul_nonneg hh.le hT_pos.le) hhT 2
          rw [mul_pow, one_pow] at hb; exact hb
        have h2 : T ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hT_pos.le huT 2
        have hterm1 : (T / 2) ^ 2 * (h ^ 2 * ‖u‖ ^ 2 / 4) ≤ ‖u‖ ^ 2 / 16 := by
          calc (T / 2) ^ 2 * (h ^ 2 * ‖u‖ ^ 2 / 4) = (h ^ 2 * T ^ 2) * (‖u‖ ^ 2 / 16) := by ring
            _ ≤ 1 * (‖u‖ ^ 2 / 16) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ‖u‖ ^ 2 / 16 := one_mul _
        have hterm2 : (T / 2) ^ 2 * 1 ≤ ‖u‖ ^ 2 / 4 := by linarith
        have hdist : (T / 2) ^ 2 * (1 + h ^ 2 * ‖u‖ ^ 2 / 4) =
            (T / 2) ^ 2 * 1 + (T / 2) ^ 2 * (h ^ 2 * ‖u‖ ^ 2 / 4) := by ring
        rw [hdist]; linarith [sq_nonneg ‖u‖]
      exact le_of_sq_le_sq hsq (norm_nonneg u)
    have hmem_ext : stereoS (B.z n) U hU h u ∈ extS := by
      simp only [extS, Set.mem_ofPred_eq]
      change T / 2 * h ≤ ‖stereo (B.z n) U h u - (B.z n : Amb d)‖
      rw [← le_div_iff₀ hh, hch_z]; exact hD_ge
    have hwt_id : (stereoWeight h u) ^ (-s) * ‖u‖ ^ (-((d : ℝ) + α)) =
        (‖u‖ / stereoWeight h u) ^ (-(d : ℝ) - α) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
      have hbu : 0 < stereoWeight h u := stereoWeight_pos h u
      rw [Real.div_rpow hu_pos.le hbu.le, show -(d : ℝ) - α = -((d : ℝ) + α) by ring,
        div_eq_mul_inv, ← Real.rpow_neg hbu.le, neg_neg, mul_assoc, ← Real.rpow_add hbu]
      have hexp : (d : ℝ) + α + -2 * (d : ℝ) = -s := by dsimp [α]; ring
      rw [hexp, mul_comm]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (stereoWeight_pos h u) _),
      abs_of_nonneg hFn0]
    calc (stereoWeight h u) ^ (-s) * Fn u * |Part3aFracOp.fracOp d α φ u|
        ≤ (stereoWeight h u) ^ (-s) * Fn u * (Cdec * Rφ ^ d * Bφ * ‖u‖ ^ (-((d : ℝ) + α))) :=
          mul_le_mul_of_nonneg_left (hLφ_tail u (le_trans hT2R huT))
            (mul_nonneg (Real.rpow_nonneg (stereoWeight_pos h u).le _) hFn0)
      _ = (Cdec * Rφ ^ d * Bφ) * (((stereoWeight h u) ^ (-s) * ‖u‖ ^ (-((d : ℝ) + α))) * Fn u) := by ring
      _ = (Cdec * Rφ ^ d * Bφ) * (gS (stereoS (B.z n) U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))) := by
          rw [hwt_id]; simp only [gS, Set.indicator_of_mem hmem_ext]; change _ = (Cdec * Rφ ^ d * Bφ) *
            (((‖stereo (B.z n) U h u - (B.z n : Amb d)‖ / h) ^ (-(d : ℝ) - α) * Fn u) *
              (stereoWeight h u) ^ (-2 * (d : ℝ)))
          rw [hch_z]; ring
  have hgS_nn_ae : ∀ᵐ u ∂volume, 0 ≤ gS (stereoS (B.z n) U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
    rw [Filter.Eventually, mem_ae_iff]
    refine le_antisymm ((measure_mono fun u hu => ?_).trans hbad.le) bot_le
    by_contra hne
    apply hu
    refine mul_nonneg ?_ (Real.rpow_nonneg (stereoWeight_pos h u).le _)
    dsimp only [gS]
    by_cases hmem : stereoS (B.z n) U hU h u ∈ extS
    · rw [Set.indicator_of_mem hmem]
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh.le) _)
        (Fpot_nonneg (by omega) (by have := B.hN n; omega) (B.hmin n) (fun j hj => hne ⟨j, hj⟩))
    · rw [Set.indicator_of_notMem hmem]
  calc |∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
          (stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u|
      ≤ ∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
          |(stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
          (Cdec * Rφ ^ d * Bφ) * (gS (stereoS (B.z n) U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))) :=
        integral_mono_ae hLHS_int_n.integrableOn.abs (hcov.1.const_mul _).integrableOn hpt_ext
    _ = (Cdec * Rφ ^ d * Bφ) * ∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
          gS (stereoS (B.z n) U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := integral_const_mul _ _
    _ ≤ (Cdec * Rφ ^ d * Bφ) * ∫ u : Ed d,
          gS (stereoS (B.z n) U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hcov.1 hgS_nn_ae) (by positivity)
    _ = (Cdec * Rφ ^ d * Bφ) * (h ^ (-(d : ℝ)) * ∫ y : S d, gS y ∂(surfMeasure d)) := by rw [← hcov.2]
    _ = (Cdec * Rφ ^ d * Bφ) * (h ^ (-(d : ℝ)) * ∫ y in extS,
          (‖(y : Amb d) - (B.z n : Amb d)‖ / h) ^ (-(d : ℝ) - α) *
            Fpot s (B.x n) (by have := B.hN n; omega) y ∂(surfMeasure d)) := by
        rw [integral_indicator hextS_meas]
    _ ≤ (Cdec * Rφ ^ d * Bφ) * (Ctail * (T / 2) ^ (-α)) :=
        mul_le_mul_of_nonneg_left htail_bd (by positivity)
    _ = (Cdec * Rφ ^ d * Bφ) * Ctail * (2 : ℝ) ^ α * T ^ (-α) := by
        rw [Real.div_rpow hT_pos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring

/-- Helper: Step 2 (`LHS_n → ∫ F_blowup * fracOp φ`) for `F_blowup_weak_eq`. -/
private lemma F_blowup_weak_eq_LHS_lim {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    (φ : Ed d → ℝ) (hφ_c1 : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    {M_F Cdec Bφ Rφ : ℝ} (hMF_pos : 0 < M_F) (hCdec : 0 < Cdec) (hBφ_pos : 0 < Bφ) (hRφ_ge1 : 1 ≤ Rφ)
    (hF_bd : ∀ x : Ed d, 0 ≤ F_blowup hd hs_gt hsd B x ∧ F_blowup hd hs_gt hsd B x ≤ M_F)
    (hF_cons : ∀ {L : ℝ} (hL : 4 ≤ L), ∀ x ∈ Metric.closedBall (0 : Ed d) L,
      FnearLimENN hd B L x ≠ ⊤ ∧ F_blowup hd hs_gt hsd B x = F_lim hd hs_gt hsd B hL x)
    (hLφ_bd : ∀ u : Ed d, |Part3aFracOp.fracOp d ((d : ℝ) - s) φ u| ≤ Cdec * Bφ)
    (hLφ_tail : ∀ u : Ed d, 2 * Rφ ≤ ‖u‖ →
      |Part3aFracOp.fracOp d ((d : ℝ) - s) φ u| ≤
        Cdec * Rφ ^ d * Bφ * ‖u‖ ^ (-((d : ℝ) + ((d : ℝ) - s))))
    (hF_Lφ_int : Integrable (fun u : Ed d => F_blowup hd hs_gt hsd B u *
      Part3aFracOp.fracOp d ((d : ℝ) - s) φ u) volume) :
    let α : ℝ := (d : ℝ) - s
    Tendsto (fun n : ℕ =>
      ∫ u : Ed d, (stereoWeight (hAnom d (B.N n) (B.x n)) u) ^ (-s) *
        Fpot s (B.x n) (by have := B.hN n; omega)
          (stereoS (B.z n) (tangentFrame (B.z n)) (tangentFrame_ortho (B.z n))
            (hAnom d (B.N n) (B.x n)) u) *
        Part3aFracOp.fracOp d α φ u)
      (blowupUF : Filter ℕ)
      (nhds (∫ u : Ed d, F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u)) := by
  intro α
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  obtain ⟨Ctail, hCtail, htail_n⟩ := Fpot_weighted_tail_le hd hs_gt hsd
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Iext : ℝ := ∫ v in (Metric.ball (0 : Ed d) 1)ᶜ, ‖v‖ ^ (-((d : ℝ) + α))
  have hIext_nn : 0 ≤ Iext :=
    setIntegral_nonneg measurableSet_ball.compl fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  let C_ext : ℝ := M_F * (Cdec * Rφ ^ d * Bφ) * (Iext + 1) +
    (Cdec * Rφ ^ d * Bφ) * Ctail * (2 : ℝ) ^ α + 1
  have hCext_pos : 0 < C_ext := by positivity
  let T : ℝ := max (max 4 (2 * Rφ)) ((ε / (4 * C_ext)) ^ (-1 / α) + 1)
  have hT4 : 4 ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT2R : 2 * Rφ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_pos : 0 < T := by linarith
  have hT_tail_small : C_ext * T ^ (-α) < ε / 4 := by
    have hgt : (ε / (4 * C_ext)) ^ (-1 / α) < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hpow : T ^ (-α) < ((ε / (4 * C_ext)) ^ (-1 / α)) ^ (-α) :=
      Real.rpow_lt_rpow_of_neg (by positivity) hgt (by linarith)
    rw [← Real.rpow_mul (by positivity), show (-1 / α) * (-α) = 1 by field_simp [hα0.ne'],
      Real.rpow_one] at hpow
    calc C_ext * T ^ (-α) < C_ext * (ε / (4 * C_ext)) := mul_lt_mul_of_pos_left hpow hCext_pos
      _ = ε / 4 := by field_simp [hCext_pos.ne']
  obtain ⟨hint_T, ht_L1⟩ := tendsto_Fpot_L1_ball hd hs_gt hsd B hT4
  have hF_eq_T : ∀ u ∈ Metric.ball (0 : Ed d) T,
      F_blowup hd hs_gt hsd B u = F_lim hd hs_gt hsd B hT4 u := fun u hu =>
    (hF_cons hT4 u (Metric.ball_subset_closedBall hu)).2
  let VT : ℝ := (volume (Metric.ball (0 : Ed d) T)).toReal
  have hVT_pos : 0 < VT := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 hT_pos).ne' measure_ball_lt_top.ne
  have hL1_ev := (Metric.tendsto_nhds.mp ht_L1) (ε / (8 * (Cdec * Bφ + 1))) (by positivity)
  have hbw_T : ∀ᶠ n in atTop,
      (1 - (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * T ^ 2 / 4) ^ (-s / 2)) *
        (M_F * VT * (Cdec * Bφ)) < ε / 8 ∧
      hAnom d (B.N n) (B.x n) * T ≤ 1 ∧
      hAnom d (B.N n) (B.x n) ≤ 1 / 16 := by
    have ht_b : Tendsto (fun t : ℝ =>
        (1 - (1 + t ^ 2 * T ^ 2 / 4) ^ (-s / 2)) * (M_F * VT * (Cdec * Bφ))) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun t : ℝ =>
          (1 - (1 + t ^ 2 * T ^ 2 / 4) ^ (-s / 2)) * (M_F * VT * (Cdec * Bφ))) :=
        (continuous_const.sub ((continuous_const.add
          ((continuous_id.pow 2).mul continuous_const |>.div_const 4)).rpow_const fun t =>
            Or.inl (by positivity : 1 + t ^ 2 * T ^ 2 / 4 ≠ 0))).mul continuous_const
      simpa using hc.tendsto 0
    have h1 : ∀ᶠ n in atTop,
        (1 - (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * T ^ 2 / 4) ^ (-s / 2)) *
          (M_F * VT * (Cdec * Bφ)) < ε / 8 :=
      ((Metric.tendsto_nhds.mp (ht_b.comp B.hh_zero)) (ε / 8) (by positivity)).mono fun n hn => by
        rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
    have h2 : ∀ᶠ n in atTop,
        hAnom d (B.N n) (B.x n) * T ≤ 1 ∧ hAnom d (B.N n) (B.x n) ≤ 1 / 16 :=
      ((Metric.tendsto_nhds.mp B.hh_zero) (min T⁻¹ (1 / 16)) (by positivity)).mono fun n hn => by
        rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := B.hN n; omega) (B.x n))] at hn
        have ha := lt_of_lt_of_le hn (min_le_left _ _)
        have hb := lt_of_lt_of_le hn (min_le_right _ _)
        have hmul := mul_lt_mul_of_pos_right ha hT_pos
        rw [inv_mul_cancel₀ hT_pos.ne'] at hmul
        exact ⟨hmul.le, hb.le⟩
    exact h1.and h2
  filter_upwards [hL1_ev, blowupUF_le_atTop hbw_T] with n hL1_n ⟨hbw_n, hhT, hh16⟩
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  let Fn : Ed d → ℝ := fun u =>
    Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u)
  have hLHS_int_n : Integrable (fun u : Ed d =>
      (stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u) volume :=
    (stereo_fracOp_pairing_exact hd hs_gt hsd (B.x n) (B.z n) U hU hh
      (KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n))
      (anchorPot s (B.x n) (by have := B.hN n; omega)) hφ_c1 hφ_supp).1
  have hsplit_int :
      (∫ u : Ed d, (stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u) -
        (∫ u : Ed d, F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u) =
      (∫ u in Metric.ball (0 : Ed d) T,
        ((stereoWeight h u) ^ (-s) * Fn u - F_blowup hd hs_gt hsd B u) *
          Part3aFracOp.fracOp d α φ u) +
      (∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
        (stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u) -
      (∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
        F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u) := by
    rw [← integral_add_compl measurableSet_ball hLHS_int_n,
      ← integral_add_compl measurableSet_ball hF_Lφ_int]
    have hsub_in : (∫ u in Metric.ball (0 : Ed d) T,
          (stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u) -
        (∫ u in Metric.ball (0 : Ed d) T,
          F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u) =
        ∫ u in Metric.ball (0 : Ed d) T,
          ((stereoWeight h u) ^ (-s) * Fn u - F_blowup hd hs_gt hsd B u) *
            Part3aFracOp.fracOp d α φ u := by
      rw [← integral_sub hLHS_int_n.integrableOn hF_Lφ_int.integrableOn]
      exact setIntegral_congr_fun measurableSet_ball fun u _ => by ring
    linarith
  have h1_le_T : 1 ≤ 1 + h ^ 2 * T ^ 2 / 4 := by
    have hnn : 0 ≤ h ^ 2 * T ^ 2 / 4 := by positivity
    linarith
  have hin_le : |∫ u in Metric.ball (0 : Ed d) T,
      ((stereoWeight h u) ^ (-s) * Fn u - F_blowup hd hs_gt hsd B u) *
        Part3aFracOp.fracOp d α φ u| < ε / 4 := by
    have hbw_le1 : ∀ u : Ed d, (stereoWeight h u) ^ (-s) ≤ 1 := fun u =>
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_stereoWeight_rig h u) (by linarith)
    have hbw_ge : ∀ u ∈ Metric.ball (0 : Ed d) T,
        (1 + h ^ 2 * T ^ 2 / 4) ^ (-s / 2) ≤ (stereoWeight h u) ^ (-s) := fun u hu => by
      have huT : ‖u‖ < T := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hu_sq : ‖u‖ ^ 2 ≤ T ^ 2 := by nlinarith [norm_nonneg u]
      have hsq_le : 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≤ 1 + h ^ 2 * T ^ 2 / 4 := by nlinarith [sq_nonneg h]
      unfold stereoWeight
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (-s) = -s / 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by linarith)
    have hL1_bd : ∫ u in Metric.ball (0 : Ed d) T, |Fn u - F_blowup hd hs_gt hsd B u| <
        ε / (8 * (Cdec * Bφ + 1)) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _)] at hL1_n
      have heq : ∫ u in Metric.ball (0 : Ed d) T, |Fn u - F_blowup hd hs_gt hsd B u| =
          ∫ u in Metric.ball (0 : Ed d) T, |Fn u - F_lim hd hs_gt hsd B hT4 u| :=
        setIntegral_congr_fun measurableSet_ball fun u hu => by rw [hF_eq_T u hu]
      rw [heq]; exact hL1_n
    have hFn_sub_int : IntegrableOn (fun u => |Fn u - F_blowup hd hs_gt hsd B u|)
        (Metric.ball (0 : Ed d) T) volume := by
      have hFpot_int : IntegrableOn Fn (Metric.ball (0 : Ed d) T) volume :=
        Fpot_stereo_integrableOn_ball hs0 hsd B n hT_pos
      have hFbl_int : IntegrableOn (F_blowup hd hs_gt hsd B) (Metric.ball (0 : Ed d) T) volume :=
        hint_T.congr_fun (fun u hu => (hF_eq_T u hu).symm) measurableSet_ball
      exact (hFpot_int.sub hFbl_int).abs
    have hdom_in : IntegrableOn (fun u : Ed d =>
        (Cdec * Bφ) * |Fn u - F_blowup hd hs_gt hsd B u| +
          (1 - (1 + h ^ 2 * T ^ 2 / 4) ^ (-s / 2)) * (M_F * (Cdec * Bφ)))
        (Metric.ball (0 : Ed d) T) volume :=
      (hFn_sub_int.const_mul (Cdec * Bφ)).add (integrableOn_const (hs := measure_ball_lt_top.ne))
    have hpt_in : ∀ u ∈ Metric.ball (0 : Ed d) T,
        |((stereoWeight h u) ^ (-s) * Fn u - F_blowup hd hs_gt hsd B u) *
            Part3aFracOp.fracOp d α φ u| ≤
        (Cdec * Bφ) * |Fn u - F_blowup hd hs_gt hsd B u| +
          (1 - (1 + h ^ 2 * T ^ 2 / 4) ^ (-s / 2)) * (M_F * (Cdec * Bφ)) := by
      intro u hu
      have hfac : (stereoWeight h u) ^ (-s) * Fn u - F_blowup hd hs_gt hsd B u =
          (stereoWeight h u) ^ (-s) * (Fn u - F_blowup hd hs_gt hsd B u) -
            (1 - (stereoWeight h u) ^ (-s)) * F_blowup hd hs_gt hsd B u := by ring
      rw [abs_mul, hfac]
      have h1 : |(stereoWeight h u) ^ (-s) * (Fn u - F_blowup hd hs_gt hsd B u) -
          (1 - (stereoWeight h u) ^ (-s)) * F_blowup hd hs_gt hsd B u| ≤
          |Fn u - F_blowup hd hs_gt hsd B u| +
            (1 - (1 + h ^ 2 * T ^ 2 / 4) ^ (-s / 2)) * M_F := by
        have htri := abs_sub ((stereoWeight h u) ^ (-s) * (Fn u - F_blowup hd hs_gt hsd B u))
          ((1 - (stereoWeight h u) ^ (-s)) * F_blowup hd hs_gt hsd B u)
        have ha : |(stereoWeight h u) ^ (-s) * (Fn u - F_blowup hd hs_gt hsd B u)| ≤
            |Fn u - F_blowup hd hs_gt hsd B u| := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (stereoWeight_pos h u) _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hbw_le1 u)
        have hb : |(1 - (stereoWeight h u) ^ (-s)) * F_blowup hd hs_gt hsd B u| ≤
            (1 - (1 + h ^ 2 * T ^ 2 / 4) ^ (-s / 2)) * M_F := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hbw_le1 u)),
            abs_of_nonneg (hF_bd u).1]
          exact mul_le_mul (by linarith [hbw_ge u hu]) (hF_bd u).2 (hF_bd u).1
            (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos h1_le_T (by linarith)))
        linarith
      calc _ ≤ (|Fn u - F_blowup hd hs_gt hsd B u| +
              (1 - (1 + h ^ 2 * T ^ 2 / 4) ^ (-s / 2)) * M_F) * (Cdec * Bφ) :=
            mul_le_mul h1 (hLφ_bd u) (abs_nonneg _) (add_nonneg (abs_nonneg _)
              (mul_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos h1_le_T (by linarith))) hMF_pos.le))
        _ = _ := by ring
    have hmono := setIntegral_mono_on
      ((hLHS_int_n.integrableOn.sub hF_Lφ_int.integrableOn).congr_fun
        (fun u _ => by dsimp only [Pi.sub_apply, α]; ring) measurableSet_ball).abs
      hdom_in measurableSet_ball hpt_in
    rw [integral_add (hFn_sub_int.const_mul (Cdec * Bφ)) (integrableOn_const (hs := measure_ball_lt_top.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    have hterm1 : (Cdec * Bφ) * ∫ u in Metric.ball (0 : Ed d) T, |Fn u - F_blowup hd hs_gt hsd B u| < ε / 8 := by
      calc (Cdec * Bφ) * ∫ u in Metric.ball (0 : Ed d) T, |Fn u - F_blowup hd hs_gt hsd B u|
          ≤ (Cdec * Bφ + 1) * ∫ u in Metric.ball (0 : Ed d) T, |Fn u - F_blowup hd hs_gt hsd B u| :=
            mul_le_mul_of_nonneg_right (by linarith) (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _)
        _ < (Cdec * Bφ + 1) * (ε / (8 * (Cdec * Bφ + 1))) :=
            mul_lt_mul_of_pos_left hL1_bd (by positivity)
        _ = ε / 8 := by field_simp [(by positivity : (0 : ℝ) < Cdec * Bφ + 1).ne']
    calc |∫ u in Metric.ball (0 : Ed d) T,
            ((stereoWeight h u) ^ (-s) * Fn u - F_blowup hd hs_gt hsd B u) *
              Part3aFracOp.fracOp d α φ u|
        ≤ ∫ u in Metric.ball (0 : Ed d) T,
            |((stereoWeight h u) ^ (-s) * Fn u - F_blowup hd hs_gt hsd B u) *
              Part3aFracOp.fracOp d α φ u| := abs_integral_le_integral_abs
      _ ≤ (Cdec * Bφ) * (∫ u in Metric.ball (0 : Ed d) T, |Fn u - F_blowup hd hs_gt hsd B u|) +
            VT * ((1 - (1 + h ^ 2 * T ^ 2 / 4) ^ (-s / 2)) * (M_F * (Cdec * Bφ))) := hmono
      _ < ε / 4 := by linarith
  have hlim_ext_le : |∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
      F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u| ≤
      M_F * (Cdec * Rφ ^ d * Bφ) * Iext * T ^ (-α) := by
    have hint_ext : IntegrableOn (fun u : Ed d => ‖u‖ ^ (-((d : ℝ) + α)))
        (Metric.ball (0 : Ed d) T)ᶜ volume :=
      Part3aFracOp.integrableOn_norm_rpow_compl_ball (by linarith) hT_pos
    have heval_ext : ∫ u in (Metric.ball (0 : Ed d) T)ᶜ, ‖u‖ ^ (-((d : ℝ) + α)) =
        T ^ (-α) * Iext := by
      have h1 := Part3aFracOp.setIntegral_norm_rpow_compl_ball (d := d) (q := (d : ℝ) + α) hT_pos
      rw [show (d : ℝ) - ((d : ℝ) + α) = -α by ring] at h1
      exact h1
    calc |∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
            F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u|
        ≤ ∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
            |F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u| := abs_integral_le_integral_abs
      _ ≤ ∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
            (M_F * (Cdec * Rφ ^ d * Bφ)) * ‖u‖ ^ (-((d : ℝ) + α)) := by
          refine setIntegral_mono_on hF_Lφ_int.integrableOn.abs (hint_ext.const_mul _)
            measurableSet_ball.compl fun u hu => ?_
          have huT : T ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
          rw [abs_mul, abs_of_nonneg (hF_bd u).1]
          calc F_blowup hd hs_gt hsd B u * |Part3aFracOp.fracOp d α φ u|
              ≤ M_F * (Cdec * Rφ ^ d * Bφ * ‖u‖ ^ (-((d : ℝ) + α))) :=
                mul_le_mul (hF_bd u).2 (hLφ_tail u (le_trans hT2R huT)) (abs_nonneg _) hMF_pos.le
            _ = _ := by ring
      _ = M_F * (Cdec * Rφ ^ d * Bφ) * Iext * T ^ (-α) := by
          rw [integral_const_mul, heval_ext]; ring
  have hn_ext_le : |∫ u in (Metric.ball (0 : Ed d) T)ᶜ,
      (stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u| ≤
      (Cdec * Rφ ^ d * Bφ) * Ctail * (2 : ℝ) ^ α * T ^ (-α) := by
    obtain ⟨htail_int, htail_bd⟩ := htail_n (B.N n) (B.hN n) (B.x n) (B.hmin n) hh16 (B.z n)
      (T := T / 2) (by linarith)
    exact F_blowup_weak_eq_n_ext_le hd hs_gt hsd B φ hCdec hBφ_pos hRφ_ge1 hCtail hT4 hT2R n
      hhT hh16 hLφ_tail htail_int htail_bd hLHS_int_n
  have hcomb_ext : M_F * (Cdec * Rφ ^ d * Bφ) * Iext * T ^ (-α) +
      (Cdec * Rφ ^ d * Bφ) * Ctail * (2 : ℝ) ^ α * T ^ (-α) ≤ C_ext * T ^ (-α) := by
    have h1 : M_F * (Cdec * Rφ ^ d * Bφ) * Iext + (Cdec * Rφ ^ d * Bφ) * Ctail * (2 : ℝ) ^ α ≤ C_ext := by
      have hpos : 0 ≤ M_F * (Cdec * Rφ ^ d * Bφ) := by positivity
      dsimp [C_ext]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT_pos.le (-α))
    linarith
  rw [Real.dist_eq, hsplit_int]
  have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c => by
    calc |a + b - c| = |(a + b) + (-c)| := by ring_nf
      _ ≤ |a + b| + |-c| := abs_add_le _ _
      _ ≤ (|a| + |b|) + |c| := by rw [abs_neg]; gcongr; exact abs_add_le a b
      _ = _ := by ring
  have h3 := htri
    (∫ u in Metric.ball (0 : Ed d) T,
      ((stereoWeight h u) ^ (-s) * Fn u - F_blowup hd hs_gt hsd B u) * Part3aFracOp.fracOp d α φ u)
    (∫ u in (Metric.ball (0 : Ed d) T)ᶜ, (stereoWeight h u) ^ (-s) * Fn u * Part3aFracOp.fracOp d α φ u)
    (∫ u in (Metric.ball (0 : Ed d) T)ᶜ, F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u)
  linarith [h3, hin_le, hlim_ext_le, hn_ext_le, hcomb_ext, hT_tail_small]

/-- Passing `stereo_fracOp_pairing_exact` to the `blowupUF`-limit gives the exact fractional
Laplacian equation `∫ F_blowup * L_α φ = invConst * (∫ φ dμ - (sphereArea d)⁻¹ * ∫ φ)` (§7). -/
theorem F_blowup_weak_eq {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    (φ : Ed d → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    let α : ℝ := (d : ℝ) - s
    ∫ u : Ed d, F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u =
      Part3aRieszInv.invConst d α *
        ((∫ w : Ed d, φ w ∂(blowupMeasure hd B)) - (sphereArea d)⁻¹ * ∫ u : Ed d, φ u) := by
  intro α
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  have hI_pos : 0 < uniformPotential d s := uniformPotential_pos hd hsd
  obtain ⟨M_F, hMF_pos, hF_bd, hF_cons⟩ := F_blowup_global_bound hd hs_gt hsd B
  obtain ⟨Cp, hCp, hball_n⟩ := blowupPt_card_ball_le hd B
  obtain ⟨Ctail, hCtail, htail_n⟩ := Fpot_weighted_tail_le hd hs_gt hsd
  obtain ⟨Cdec, hCdec, hdec_all⟩ := Part3aFracOp.fracOp_bound_and_decay hd hα0 hα1 0
  -- Support radius R_φ ≥ 1 and C^1 bound B_φ ≥ 1 for φ
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isBounded.subset_closedBall (0 : Ed d)
  let Rφ : ℝ := max R₀ 1
  have hRφ_ge1 : 1 ≤ Rφ := le_max_right _ _
  have htsupp_φ : tsupport φ ⊆ Metric.closedBall (0 : Ed d) (Rφ * 1) := by
    rw [mul_one]; exact hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨B₀, hB₀⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_supp
  obtain ⟨B₁, hB₁⟩ := (hφ_c1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hφ_supp.fderiv ℝ)
  let Bφ : ℝ := max (max B₀ B₁) 1
  have hBφ_pos : 0 < Bφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_d : ∀ j ≤ (0 + 1 : ℕ), ∀ u : Ed d, ‖iteratedFDeriv ℝ j φ u‖ ≤ Bφ * (1 : ℝ) ^ (-(j : ℝ)) := by
    intro j hj u
    rw [Real.one_rpow, mul_one]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [norm_iteratedFDeriv_zero]; exact (hB₀ u).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [norm_iteratedFDeriv_one]; exact (hB₁ u).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨_, hLφ_sup, hLφ_dec⟩ := hdec_all 1 Bφ Rφ 0 φ zero_lt_one hBφ_pos.le (by linarith)
    hφ_c1 htsupp_φ hφ_d
  have hLφ_bd : ∀ u : Ed d, |Part3aFracOp.fracOp d α φ u| ≤ Cdec * Bφ := fun u => by
    have h1 := hLφ_sup 0 le_rfl u
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, Real.one_rpow, mul_one] at h1
    exact h1
  have hLφ_tail : ∀ u : Ed d, 2 * Rφ ≤ ‖u‖ →
      |Part3aFracOp.fracOp d α φ u| ≤ Cdec * Rφ ^ d * Bφ * ‖u‖ ^ (-((d : ℝ) + α)) := fun u hu => by
    have h1 := hLφ_dec 0 le_rfl u (by simpa [mul_one, sub_zero] using hu)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.one_rpow, mul_one, sub_zero,
      Nat.cast_zero, add_zero] at h1
    exact h1
  have hLφ_int : Integrable (Part3aFracOp.fracOp d α φ) volume :=
    Part3aFracOp.fracOp_integrable_of_c1_compact hd hα0 hα1 hφ_c1 hφ_supp
  -- Measurability & integrability of F_blowup * fracOp φ
  have hF_meas : AEStronglyMeasurable (F_blowup hd hs_gt hsd B) volume := by
    have hcov : (Set.univ : Set (Ed d)) = ⋃ k : ℕ, Metric.ball (0 : Ed d) ((k : ℝ) + 4) := by
      ext u; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖u‖; exact ⟨k, by linarith⟩
    rw [← Measure.restrict_univ (μ := (volume : Measure (Ed d))), hcov, aestronglyMeasurable_iUnion_iff]
    intro k
    have hk4 : 4 ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hint_k := (tendsto_Fpot_L1_ball hd hs_gt hsd B hk4).1
    refine hint_k.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    exact (hF_cons hk4 u (Metric.ball_subset_closedBall hu)).2.symm
  have hF_Lφ_int : Integrable (fun u : Ed d => F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u)
      volume := by
    refine (hLφ_int.norm.const_mul M_F).mono' (hF_meas.mul hLφ_int.aestronglyMeasurable)
      (ae_of_all _ fun u => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hF_bd u).1]
    exact mul_le_mul_of_nonneg_right (hF_bd u).2 (norm_nonneg _)
  -- Step 1: RHS of finite-n stereo_fracOp_pairing_exact converges along blowupUF to the target RHS
  let RHS_n : ℕ → ℝ := fun n =>
    Part3aRieszInv.invConst d α *
      ((KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n),
          (stereoWeight (hAnom d (B.N n) (B.x n)) (blowupPt B n i)) ^ s * φ (blowupPt B n i) -
        (anchorPot s (B.x n) (by have := B.hN n; omega) * (hAnom d (B.N n) (B.x n)) ^ d /
          (KAnom d (B.N n) (B.x n) * uniformPotential d s * sphereArea d)) *
          ∫ w : Ed d, (stereoWeight (hAnom d (B.N n) (B.x n)) w) ^ (s - 2 * (d : ℝ)) * φ w)
  have hRHS_lim : Tendsto RHS_n (blowupUF : Filter ℕ) (nhds (Part3aRieszInv.invConst d α *
      ((∫ w : Ed d, φ w ∂(blowupMeasure hd B)) - (sphereArea d)⁻¹ * ∫ u : Ed d, φ u))) := by
    -- 1a. Empirical sum with b_n^s weight → ∫ φ ∂μ
    let φCc : C_c(Ed d, ℝ) := ⟨⟨φ, hφ_cd.continuous⟩, hφ_supp⟩
    have ht_emp := tendsto_blowupEmpSum hd B φCc
    have hdiff_emp : Tendsto (fun n =>
        (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n),
          (stereoWeight (hAnom d (B.N n) (B.x n)) (blowupPt B n i)) ^ s * φ (blowupPt B n i) -
        blowupEmpSum B n φCc) atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let B_e : ℝ := Cp * Rφ ^ d * Bφ + 1
      have hbw_ev : ∀ᶠ n in atTop,
          ((1 + (hAnom d (B.N n) (B.x n)) ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * B_e < ε := by
        have ht : Tendsto (fun t : ℝ => ((1 + t ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * B_e)
            (nhds 0) (nhds 0) := by
          have hc : Continuous (fun t : ℝ => ((1 + t ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * B_e) :=
            (((continuous_const.add ((continuous_id.pow 2).mul continuous_const |>.div_const 4)).rpow_const
              fun t => Or.inl (by positivity : 1 + t ^ 2 * Rφ ^ 2 / 4 ≠ 0)).sub continuous_const).mul
              continuous_const
          simpa using hc.tendsto 0
        exact ((Metric.tendsto_nhds.mp (ht.comp B.hh_zero)) ε hε).mono fun n hn => by
          rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
      filter_upwards [hball_n 0 hRφ_ge1, hbw_ev] with n hcard_n hbw_n
      set h := hAnom d (B.N n) (B.x n)
      have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
        KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
      rw [Real.dist_eq, sub_zero]
      unfold blowupEmpSum
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
      let SR := Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - 0‖ ≤ Rφ)
      have hsub : ∑ i : Fin (B.N n),
          ((stereoWeight h (blowupPt B n i)) ^ s * φ (blowupPt B n i) - φ (blowupPt B n i)) =
          ∑ i ∈ SR, ((stereoWeight h (blowupPt B n i)) ^ s * φ (blowupPt B n i) - φ (blowupPt B n i)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, not_le] at hi
        have h0 : φ (blowupPt B n i) = 0 := by
          by_contra hne
          have hmem := htsupp_φ (subset_tsupport _ hne)
          rw [Metric.mem_closedBall, dist_zero_right, mul_one] at hmem; linarith
        rw [h0, mul_zero, sub_self]
      change (KAnom d (B.N n) (B.x n))⁻¹ *
        |∑ i : Fin (B.N n),
          ((stereoWeight h (blowupPt B n i)) ^ s * φ (blowupPt B n i) - φ (blowupPt B n i))| < ε
      rw [hsub]
      have h1_le_base : 1 ≤ 1 + h ^ 2 * Rφ ^ 2 / 4 := by
        have hnn : 0 ≤ h ^ 2 * Rφ ^ 2 / 4 := by positivity
        linarith
      have hterm : ∀ i ∈ SR,
          |(stereoWeight h (blowupPt B n i)) ^ s * φ (blowupPt B n i) - φ (blowupPt B n i)| ≤
          ((1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * Bφ := by
        intro i hi
        simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at hi
        have hfac : (stereoWeight h (blowupPt B n i)) ^ s * φ (blowupPt B n i) - φ (blowupPt B n i) =
            ((stereoWeight h (blowupPt B n i)) ^ s - 1) * φ (blowupPt B n i) := by ring
        rw [hfac, abs_mul]
        have hge1 : 1 ≤ (stereoWeight h (blowupPt B n i)) ^ s :=
          Real.one_le_rpow (one_le_stereoWeight_rig h (blowupPt B n i)) hs0.le
        have hle_b : (stereoWeight h (blowupPt B n i)) ^ s ≤ (1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) := by
          unfold stereoWeight
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          have hwi_sq : ‖blowupPt B n i‖ ^ 2 ≤ Rφ ^ 2 := by nlinarith [norm_nonneg (blowupPt B n i)]
          have hsq : 1 + h ^ 2 * ‖blowupPt B n i‖ ^ 2 / 4 ≤ 1 + h ^ 2 * Rφ ^ 2 / 4 := by
            nlinarith [sq_nonneg h]
          rw [show (1 / 2 : ℝ) * s = s / 2 by ring]
          exact Real.rpow_le_rpow (by positivity) hsq (by positivity)
        have hφ_le : |φ (blowupPt B n i)| ≤ Bφ := by
          have := hB₀ (blowupPt B n i); rw [Real.norm_eq_abs] at this
          exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
        rw [abs_of_nonneg (sub_nonneg.mpr hge1)]
        exact mul_le_mul (by linarith) hφ_le (abs_nonneg _) (by linarith)
      have hfac_nn : 0 ≤ ((1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * Bφ :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow h1_le_base (by positivity))) hBφ_pos.le
      have hcard_div : (SR.card : ℝ) / KAnom d (B.N n) (B.x n) ≤ Cp * Rφ ^ d := by
        rw [div_le_iff₀ hKpos]; linarith [hcard_n]
      calc (KAnom d (B.N n) (B.x n))⁻¹ * |∑ i ∈ SR, _|
          ≤ (KAnom d (B.N n) (B.x n))⁻¹ * ∑ _i ∈ SR, (((1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * Bφ) :=
            mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
              (inv_nonneg.mpr hKpos.le)
        _ = ((SR.card : ℝ) / KAnom d (B.N n) (B.x n)) * (((1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * Bφ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (Cp * Rφ ^ d) * (((1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * Bφ) :=
            mul_le_mul_of_nonneg_right hcard_div hfac_nn
        _ ≤ ((1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * B_e := by
            have hnn : 0 ≤ (1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1 :=
              sub_nonneg.mpr (Real.one_le_rpow h1_le_base (by positivity))
            have hleB : Cp * Rφ ^ d * Bφ ≤ B_e := by dsimp [B_e]; linarith
            calc Cp * Rφ ^ d * (((1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * Bφ)
                = ((1 + h ^ 2 * Rφ ^ 2 / 4) ^ (s / 2) - 1) * (Cp * Rφ ^ d * Bφ) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hleB hnn
        _ < ε := hbw_n
    have ht_emp_w : Tendsto (fun n =>
        (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n),
          (stereoWeight (hAnom d (B.N n) (B.x n)) (blowupPt B n i)) ^ s * φ (blowupPt B n i))
        (blowupUF : Filter ℕ) (nhds (∫ w : Ed d, φ w ∂(blowupMeasure hd B))) := by
      have h1 := (hdiff_emp.mono_left blowupUF_le_atTop).add ht_emp
      change Tendsto (fun n =>
          ((KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n),
            (stereoWeight (hAnom d (B.N n) (B.x n)) (blowupPt B n i)) ^ s * φ (blowupPt B n i) -
            blowupEmpSum B n φCc) + blowupEmpSum B n φCc)
          (blowupUF : Filter ℕ) (nhds (0 + ∫ w : Ed d, φ w ∂(blowupMeasure hd B))) at h1
      simpa only [zero_add, sub_add_cancel] using h1
    -- 1b. Background coefficient → (sphereArea d)⁻¹ (since a_n / N_n → I)
    have hN_top : Tendsto B.N atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨n₀, hn₀⟩ := (Filter.tendsto_atTop_atTop.mp B.hK_top) ((b : ℝ) * (2 : ℝ) ^ d + 1)
      refine ⟨n₀, fun n hn => ?_⟩
      have hK_le : KAnom d (B.N n) (B.x n) ≤ (B.N n : ℝ) * (2 : ℝ) ^ d := by
        unfold KAnom
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hAnom_pos (by have := B.hN n; omega) (B.x n)).le
            (hAnom_le_two (by have := B.hN n; omega) (B.x n)) d)
          (Nat.cast_nonneg _)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hlt : (b : ℝ) < (B.N n : ℝ) := by nlinarith [hn₀ n hn]
      exact_mod_cast hlt.le
    have ha_lim : Tendsto (fun n =>
        anchorPot s (B.x n) (by have := B.hN n; omega) * (hAnom d (B.N n) (B.x n)) ^ d /
          (KAnom d (B.N n) (B.x n) * uniformPotential d s * sphereArea d))
        atTop (nhds (sphereArea d)⁻¹) := by
      have hrew : ∀ n : ℕ,
          anchorPot s (B.x n) (by have := B.hN n; omega) * (hAnom d (B.N n) (B.x n)) ^ d /
            (KAnom d (B.N n) (B.x n) * uniformPotential d s * sphereArea d) =
          (anchorPot s (B.x n) (by have := B.hN n; omega) / (B.N n : ℝ)) /
            (uniformPotential d s * sphereArea d) := fun n => by
        unfold KAnom
        have hh_ne : (hAnom d (B.N n) (B.x n)) ^ d ≠ 0 :=
          (pow_pos (hAnom_pos (by have := B.hN n; omega) (B.x n)) d).ne'
        have hN_ne : (B.N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := B.hN n; omega)
        field_simp [hh_ne, hN_ne, hI_pos.ne', hA_pos.ne']
      simp_rw [hrew]
      have ha_N : Tendsto (fun n => anchorPot s (B.x n) (by have := B.hN n; omega) / (B.N n : ℝ))
          atTop (nhds (uniformPotential d s)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := rieszEnergy_and_anchorPot_tendsto hd hs0 hsd hε
        obtain ⟨n₀, hn₀⟩ := (Filter.tendsto_atTop_atTop.mp hN_top) (max N₀ 2)
        refine ⟨n₀, fun n hn => ?_⟩
        rw [Real.dist_eq]
        exact (hN₀ (B.N n) (le_trans (le_max_left _ _) (hn₀ n hn)) (B.hN n) (B.x n) (B.hmin n)).2
      have hdiv := ha_N.div_const (uniformPotential d s * sphereArea d)
      rwa [show uniformPotential d s / (uniformPotential d s * sphereArea d) = (sphereArea d)⁻¹ by
        field_simp [hI_pos.ne', hA_pos.ne']] at hdiv
    -- 1c. ∫ b_n(w)^(s - 2d) * φ w → ∫ φ w by dominated convergence
    have hbg_int_lim : Tendsto (fun n =>
        ∫ w : Ed d, (stereoWeight (hAnom d (B.N n) (B.x n)) w) ^ (s - 2 * (d : ℝ)) * φ w)
        atTop (nhds (∫ w : Ed d, φ w)) := by
      refine tendsto_integral_of_dominated_convergence (fun w => ‖φ w‖)
        (fun n => by
          have hc : Continuous (fun w : Ed d =>
              (stereoWeight (hAnom d (B.N n) (B.x n)) w) ^ (s - 2 * (d : ℝ)) * φ w) := by
            unfold stereoWeight
            exact ((Real.continuous_sqrt.comp (continuous_const.add
              ((continuous_const.mul (continuous_norm.pow 2)).div_const 4))).rpow_const fun w =>
                Or.inl (stereoWeight_pos _ w).ne').mul hφ_cd.continuous
          exact hc.aestronglyMeasurable)
        (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_supp).norm
        (fun n => ae_of_all _ fun w => ?_)
        (ae_of_all _ fun w => ?_)
      · rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (stereoWeight_pos _ w).le _)]
        have hle1 : (stereoWeight (hAnom d (B.N n) (B.x n)) w) ^ (s - 2 * (d : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_stereoWeight_rig _ w) (by linarith)
        exact mul_le_of_le_one_left (norm_nonneg _) hle1
      · have h1 : Tendsto (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * ‖w‖ ^ 2 / 4)) ^ (s - 2 * (d : ℝ)) * φ w)
            (nhds 0) (nhds (φ w)) := by
          have hc : Continuous (fun t : ℝ =>
              (Real.sqrt (1 + t ^ 2 * ‖w‖ ^ 2 / 4)) ^ (s - 2 * (d : ℝ)) * φ w) :=
            ((Real.continuous_sqrt.comp (continuous_const.add
              ((continuous_id.pow 2).mul continuous_const |>.div_const 4))).rpow_const fun t =>
                Or.inl (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2 * ‖w‖ ^ 2 / 4)).ne').mul
              continuous_const
          simpa using hc.tendsto 0
        exact h1.comp B.hh_zero
    exact tendsto_const_nhds.mul (ht_emp_w.sub
      ((ha_lim.mono_left blowupUF_le_atTop).mul (hbg_int_lim.mono_left blowupUF_le_atTop)))
  -- Step 2: LHS of stereo_fracOp_pairing_exact equals RHS_n for every n and converges along blowupUF
  -- to ∫ F_blowup * fracOp φ!
  let LHS_n : ℕ → ℝ := fun n =>
    ∫ u : Ed d, (stereoWeight (hAnom d (B.N n) (B.x n)) u) ^ (-s) *
      Fpot s (B.x n) (by have := B.hN n; omega)
        (stereoS (B.z n) (tangentFrame (B.z n)) (tangentFrame_ortho (B.z n))
          (hAnom d (B.N n) (B.x n)) u) *
      Part3aFracOp.fracOp d α φ u
  have hLHS_eq_RHS : ∀ n : ℕ, LHS_n n = RHS_n n := fun n => by
    have hp := (stereo_fracOp_pairing_exact hd hs_gt hsd (B.x n) (B.z n)
      (tangentFrame (B.z n)) (tangentFrame_ortho (B.z n))
      (hAnom_pos (by have := B.hN n; omega) (B.x n))
      (KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n))
      (anchorPot s (B.x n) (by have := B.hN n; omega)) hφ_c1 hφ_supp).2
    dsimp [LHS_n, RHS_n]
    unfold Fpot
    rw [hp]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B.hanti n i, ↓reduceIte]; rfl
  have hLHS_lim : Tendsto LHS_n (blowupUF : Filter ℕ)
      (nhds (∫ u : Ed d, F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u)) :=
    F_blowup_weak_eq_LHS_lim hd hs_gt hsd B φ hφ_c1 hφ_supp hMF_pos hCdec hBφ_pos hRφ_ge1
      hF_bd hF_cons hLφ_bd hLφ_tail hF_Lφ_int
  have hLHS_lim' : Tendsto RHS_n (blowupUF : Filter ℕ)
      (nhds (∫ u : Ed d, F_blowup hd hs_gt hsd B u * Part3aFracOp.fracOp d α φ u)) := by
    have heq : RHS_n = LHS_n := funext fun n => (hLHS_eq_RHS n).symm
    rw [heq]; exact hLHS_lim
  exact tendsto_nhds_unique hLHS_lim' hRHS_lim

/-- Helper: upper and lower bounds on `den` in `blowup_capRatio_contradiction`. -/
private lemma blowup_den_bounds {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (B : BlowupSeq d s)
    (n : ℕ) {ρ_lim η : ℝ} (hρ_lo : (7 / 8 : ℝ) ≤ ρ_lim) (hρ_hi : ρ_lim ≤ 17 / 16)
    (hη_pos : 0 < η) (hη_small : η ≤ 1 / 16)
    (hρ_dist : |B.r n / hAnom d (B.N n) (B.x n) - ρ_lim| < η / 2)
    (hwt_n : (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * 4 / 4) ^ (-(d : ℝ)) ≥ 99 / 100)
    (hout_sub : ∀ u : Ed d,
      ‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u - (B.z n : Amb d)‖ ≤ B.r n →
        ‖u‖ < ρ_lim + η)
    (hvol_ball : ∀ r : ℝ, 0 < r → (volume (Metric.ball (0 : Ed d) r)).toReal =
      r ^ d * (volume (Metric.ball (0 : Ed d) 1)).toReal) :
    let V1 : ℝ := (volume (Metric.ball (0 : Ed d) 1)).toReal
    let den : ℝ := (B.N n : ℝ) * (sigma d (Metric.closedBall (B.z n) (B.r n))).toReal /
      KAnom d (B.N n) (B.x n)
    den ≤ (sphereArea d)⁻¹ * ((ρ_lim + η) ^ d * V1) ∧
    (sphereArea d)⁻¹ * ((99 / 100 : ℝ) * ((ρ_lim - η) ^ d * V1)) ≤ den := by
  intro V1 den
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  have hρ_pos : 0 < (sphereArea d)⁻¹ := inv_pos.mpr (sphereArea_pos d)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  have hden_eq : den = (sphereArea d)⁻¹ * (h ^ (-(d : ℝ)) *
      ∫ y : S d, (Metric.closedBall (B.z n) (B.r n)).indicator (fun _ => (1 : ℝ)) y ∂(surfMeasure d)) := by
    dsimp [den]; unfold KAnom
    have hN_ne : (B.N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := B.hN n; omega)
    have hh_ne : h ^ d ≠ 0 := (pow_pos hh d).ne'
    have hsig_eq : (sigma d (Metric.closedBall (B.z n) (B.r n))).toReal =
        (sphereArea d)⁻¹ * (surfMeasure d (Metric.closedBall (B.z n) (B.r n))).toReal := by
      rw [sigma_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (sphereArea_pos d).le)]
    rw [hsig_eq, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
    change (B.N n : ℝ) * ((sphereArea d)⁻¹ * (surfMeasure d (Metric.closedBall (B.z n) (B.r n))).toReal) /
        ((B.N n : ℝ) * h ^ d) =
      (sphereArea d)⁻¹ * (h ^ (-(d : ℝ)) * (surfMeasure d (Metric.closedBall (B.z n) (B.r n))).toReal)
    rw [Real.rpow_neg hh.le, Real.rpow_natCast]
    field_simp [hN_ne, hh_ne]
  have hcov_den := stereo_change_of_var_integral hd (B.z n) U hU hh
    (f := (Metric.closedBall (B.z n) (B.r n)).indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator measurableSet_closedBall)
    ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_closedBall)
  rw [hcov_den.2] at hden_eq
  refine ⟨?_, ?_⟩
  · rw [hden_eq]
    refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
    rw [← hvol_ball (ρ_lim + η) (by linarith)]
    have hdom : Integrable ((Metric.ball (0 : Ed d) (ρ_lim + η)).indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hpt : ∀ u : Ed d,
        (Metric.closedBall (B.z n) (B.r n)).indicator (fun _ => (1 : ℝ)) (stereoS (B.z n) U hU h u) *
          (stereoWeight h u) ^ (-2 * (d : ℝ)) ≤
        (Metric.ball (0 : Ed d) (ρ_lim + η)).indicator (fun _ => (1 : ℝ)) u := by
      intro u
      by_cases hu : stereoS (B.z n) U hU h u ∈ Metric.closedBall (B.z n) (B.r n)
      · have hu_dist : ‖stereo (B.z n) U h u - (B.z n : Amb d)‖ ≤ B.r n := by
          simpa [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, stereoS] using hu
        have hu_lt : u ∈ Metric.ball (0 : Ed d) (ρ_lim + η) := by
          rw [Metric.mem_ball, dist_zero_right]; exact hout_sub u hu_dist
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu_lt, one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_stereoWeight_rig h u)
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      · rw [Set.indicator_of_notMem hu, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) u
    calc ∫ u : Ed d, (Metric.closedBall (B.z n) (B.r n)).indicator (fun _ => (1 : ℝ))
            (stereoS (B.z n) U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))
        ≤ ∫ u : Ed d, (Metric.ball (0 : Ed d) (ρ_lim + η)).indicator (fun _ => (1 : ℝ)) u :=
          integral_mono hcov_den.1 hdom hpt
      _ = (volume (Metric.ball (0 : Ed d) (ρ_lim + η))).toReal := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  · rw [hden_eq]
    refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
    rw [← hvol_ball (ρ_lim - η) (by linarith)]
    have hdom : Integrable ((Metric.ball (0 : Ed d) (ρ_lim - η)).indicator (fun _ => (99 / 100 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hpt : ∀ u : Ed d,
        (Metric.ball (0 : Ed d) (ρ_lim - η)).indicator (fun _ => (99 / 100 : ℝ)) u ≤
        (Metric.closedBall (B.z n) (B.r n)).indicator (fun _ => (1 : ℝ)) (stereoS (B.z n) U hU h u) *
          (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
      intro u
      by_cases hu : u ∈ Metric.ball (0 : Ed d) (ρ_lim - η)
      · have hu_lt : ‖u‖ < ρ_lim - η := by simpa [Metric.mem_ball, dist_zero_right] using hu
        have hmem_s : stereoS (B.z n) U hU h u ∈ Metric.closedBall (B.z n) (B.r n) := by
          rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
          change ‖stereo (B.z n) U h u - (B.z n : Amb d)‖ ≤ B.r n
          have h1 := stereo_dist_center (B.z n) U hU hh u
          have hle : ‖stereo (B.z n) U h u - (B.z n : Amb d)‖ / h ≤ ρ_lim - η :=
            (h1 ▸ div_le_self (norm_nonneg _) (one_le_stereoWeight_rig h u)).trans hu_lt.le
          have hlt : ρ_lim - η ≤ B.r n / h := by linarith [(abs_lt.mp hρ_dist).1]
          have hmul := (div_le_iff₀ hh).mp (hle.trans hlt)
          rwa [div_mul_cancel₀ _ hh.ne'] at hmul
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem_s, one_mul]
        have hwt_ge : (1 + h ^ 2 * 4 / 4) ^ (-(d : ℝ)) ≤ (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
          unfold stereoWeight
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            show (1 / 2 : ℝ) * (-2 * (d : ℝ)) = -(d : ℝ) by ring]
          have hu_le2 : ‖u‖ ≤ 2 := by linarith
          have hu_sq : ‖u‖ ^ 2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg u) hu_le2 2).trans (by norm_num)
          have hsq : 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≤ 1 + h ^ 2 * 4 / 4 := by
            have hnn : 0 ≤ h ^ 2 / 4 := by positivity
            calc 1 + h ^ 2 * ‖u‖ ^ 2 / 4 = 1 + (h ^ 2 / 4) * ‖u‖ ^ 2 := by ring
              _ ≤ 1 + (h ^ 2 / 4) * 4 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_sq hnn)
              _ = 1 + h ^ 2 * 4 / 4 := by ring
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith [Nat.cast_nonneg (α := ℝ) d])
        linarith
      · rw [Set.indicator_of_notMem hu]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Real.rpow_nonneg (stereoWeight_pos h u).le _)
    calc (99 / 100 : ℝ) * (volume (Metric.ball (0 : Ed d) (ρ_lim - η))).toReal
        = ∫ u : Ed d, (Metric.ball (0 : Ed d) (ρ_lim - η)).indicator (fun _ => (99 / 100 : ℝ)) u := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ ∫ u : Ed d, (Metric.closedBall (B.z n) (B.r n)).indicator (fun _ => (1 : ℝ))
            (stereoS (B.z n) U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) :=
          integral_mono hdom hcov_den.1 hpt

/-- Helper: second half of `blowup_capRatio_contradiction` at a fixed large index `n`. -/
private lemma blowup_capRatio_contradiction_at_n {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (B : BlowupSeq d s) {ρ_lim η : ℝ}
    (hρ_lo : (7 / 8 : ℝ) ≤ ρ_lim) (hρ_hi : ρ_lim ≤ 17 / 16)
    (hη_pos : 0 < η) (hη_small : η ≤ 1 / 16)
    (hV1_pos : 0 < (volume (Metric.ball (0 : Ed d) 1)).toReal)
    (hvol_ball : ∀ r : ℝ, 0 < r →
      (volume (Metric.ball (0 : Ed d) r)).toReal = r ^ d * (volume (Metric.ball (0 : Ed d) 1)).toReal)
    (hpow_lo : (5 / 6 : ℝ) < ((ρ_lim - 3 * η) / (ρ_lim + η)) ^ d)
    (hpow_hi : ((ρ_lim + 3 * η) / (ρ_lim - η)) ^ d < 7 / 6)
    (n : ℕ)
    (hflo_ge : (sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * (volume (Metric.ball (0 : Ed d) 1)).toReal) ≤
      ∫ w : Ed d, (radBumpCc (0 : Ed d) (r₁ := ρ_lim - 3 * η) (r₂ := ρ_lim - 2 * η) (by linarith)) w
        ∂(blowupMeasure hd B))
    (hfhi_le : ∫ w : Ed d,
        (radBumpCc (0 : Ed d) (r₁ := ρ_lim + 2 * η) (r₂ := ρ_lim + 5 / 2 * η) (by linarith)) w
          ∂(blowupMeasure hd B) ≤
      (sphereArea d)⁻¹ * ((ρ_lim + 3 * η) ^ d * (volume (Metric.ball (0 : Ed d) 1)).toReal))
    (hflo_n : dist
      (blowupEmpSum B n (radBumpCc (0 : Ed d) (r₁ := ρ_lim - 3 * η) (r₂ := ρ_lim - 2 * η) (by linarith)))
      (∫ w : Ed d, (radBumpCc (0 : Ed d) (r₁ := ρ_lim - 3 * η) (r₂ := ρ_lim - 2 * η) (by linarith)) w
        ∂(blowupMeasure hd B)) <
      (sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * (volume (Metric.ball (0 : Ed d) 1)).toReal) / 100)
    (hfhi_n : dist
      (blowupEmpSum B n (radBumpCc (0 : Ed d) (r₁ := ρ_lim + 2 * η) (r₂ := ρ_lim + 5 / 2 * η) (by linarith)))
      (∫ w : Ed d, (radBumpCc (0 : Ed d) (r₁ := ρ_lim + 2 * η) (r₂ := ρ_lim + 5 / 2 * η) (by linarith)) w
        ∂(blowupMeasure hd B)) <
      (sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * (volume (Metric.ball (0 : Ed d) 1)).toReal) / 100)
    (hρ_dist : |B.r n / hAnom d (B.N n) (B.x n) - ρ_lim| < η / 2)
    (hh16 : hAnom d (B.N n) (B.x n) ≤ 1 / 16)
    (hbw_n : Real.sqrt (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * 4 / 4) ≤ 1 + η / 4)
    (hwt_n : (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * 4 / 4) ^ (-(d : ℝ)) ≥ 99 / 100) : False := by
  have hρ_pos : 0 < (sphereArea d)⁻¹ := inv_pos.mpr (sphereArea_pos d)
  let V1 : ℝ := (volume (Metric.ball (0 : Ed d) 1)).toReal
  let flo : C_c(Ed d, ℝ) := radBumpCc (0 : Ed d) (r₁ := ρ_lim - 3 * η) (r₂ := ρ_lim - 2 * η) (by linarith)
  let fhi : C_c(Ed d, ℝ) := radBumpCc (0 : Ed d) (r₁ := ρ_lim + 2 * η) (r₂ := ρ_lim + 5 / 2 * η) (by linarith)
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
    KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  have hin_sub : ∀ u : Ed d, ‖u‖ ≤ ρ_lim - 2 * η →
      ‖stereo (B.z n) U h u - (B.z n : Amb d)‖ ≤ B.r n := fun u hu => by
    have h1 := stereo_dist_center (B.z n) U hU hh u
    have hle : ‖stereo (B.z n) U h u - (B.z n : Amb d)‖ / h ≤ ρ_lim - 2 * η :=
      (h1 ▸ div_le_self (norm_nonneg _) (one_le_stereoWeight_rig h u)).trans hu
    have hlt : ρ_lim - 2 * η ≤ B.r n / h := by linarith [(abs_lt.mp hρ_dist).1]
    have hmul := (div_le_iff₀ hh).mp (hle.trans hlt)
    rwa [div_mul_cancel₀ _ hh.ne'] at hmul
  have hout_sub : ∀ u : Ed d, ‖stereo (B.z n) U h u - (B.z n : Amb d)‖ ≤ B.r n →
      ‖u‖ < ρ_lim + η := fun u hu => by
    have h1 := stereo_dist_center (B.z n) U hU hh u
    have hdiv_le : ‖u‖ / stereoWeight h u ≤ B.r n / h := by rw [← h1]; exact div_le_div_of_nonneg_right hu hh.le
    have hdiv_lt : ‖u‖ / stereoWeight h u ≤ ρ_lim + η / 2 := hdiv_le.trans (by linarith [(abs_lt.mp hρ_dist).2])
    have hu_le2 : ‖u‖ ≤ 2 := by
      have hsq : ‖u‖ ^ 2 / (1 + h ^ 2 * ‖u‖ ^ 2 / 4) ≤ (5 / 4 : ℝ) ^ 2 := by
        rw [← stereoWeight_sq, ← div_pow]
        exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (stereoWeight_pos h u).le)
          (hdiv_lt.trans (by linarith)) 2
      have hden : 0 < 1 + h ^ 2 * ‖u‖ ^ 2 / 4 := by positivity
      rw [div_le_iff₀ hden] at hsq
      have hh2 : h ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hh.le hh16 2
      have hterm : h ^ 2 * ‖u‖ ^ 2 / 4 ≤ (1 / 16 : ℝ) ^ 2 * ‖u‖ ^ 2 / 4 := by
        have hnn : 0 ≤ ‖u‖ ^ 2 / 4 := by positivity
        calc h ^ 2 * ‖u‖ ^ 2 / 4 = h ^ 2 * (‖u‖ ^ 2 / 4) := by ring
          _ ≤ (1 / 16 : ℝ) ^ 2 * (‖u‖ ^ 2 / 4) := mul_le_mul_of_nonneg_right hh2 hnn
          _ = (1 / 16 : ℝ) ^ 2 * ‖u‖ ^ 2 / 4 := by ring
      have hu2_sq : ‖u‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
      exact le_of_sq_le_sq hu2_sq (by norm_num)
    have hbw_u : stereoWeight h u ≤ 1 + η / 4 := by
      unfold stereoWeight
      have hsq : 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≤ 1 + h ^ 2 * 4 / 4 := by
        have hu_sq : ‖u‖ ^ 2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg u) hu_le2 2).trans (by norm_num)
        have hnn : 0 ≤ h ^ 2 / 4 := by positivity
        calc 1 + h ^ 2 * ‖u‖ ^ 2 / 4 = 1 + (h ^ 2 / 4) * ‖u‖ ^ 2 := by ring
          _ ≤ 1 + (h ^ 2 / 4) * 4 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_sq hnn)
          _ = 1 + h ^ 2 * 4 / 4 := by ring
      exact (Real.sqrt_le_sqrt hsq).trans hbw_n
    have hmul := (div_le_iff₀ (stereoWeight_pos h u)).mp hdiv_lt
    have hprod : (ρ_lim + η / 2) * (1 + η / 4) < ρ_lim + η := by
      have h1 : (ρ_lim + η / 2) * (η / 4) ≤ (17 / 16 + 1 / 32) * (η / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc ‖u‖ ≤ (ρ_lim + η / 2) * stereoWeight h u := hmul
      _ ≤ (ρ_lim + η / 2) * (1 + η / 4) := mul_le_mul_of_nonneg_left hbw_u (by linarith)
      _ < ρ_lim + η := hprod
  let num : ℝ := ((Finset.univ.filter (fun i : Fin (B.N n) =>
    ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤ B.r n)).card : ℝ) / KAnom d (B.N n) (B.x n)
  have hnum_ge : blowupEmpSum B n flo ≤ num := by
    unfold blowupEmpSum num; rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hKpos.le)
    let S_ball := Finset.univ.filter (fun i : Fin (B.N n) =>
      ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤ B.r n)
    have hsub : ∑ i : Fin (B.N n), flo (blowupPt B n i) = ∑ i ∈ S_ball, flo (blowupPt B n i) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S_ball, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      have hgt : ρ_lim - 2 * η < ‖blowupPt B n i‖ := by
        by_contra hle; push Not at hle
        have h1 := hin_sub (blowupPt B n i) hle
        have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
          stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
        rw [hst_i] at h1; linarith
      exact radBump_eq_zero (0 : Ed d) (r₁ := ρ_lim - 3 * η) (r₂ := ρ_lim - 2 * η) (by linarith)
        (by rw [sub_zero]; exact hgt.le)
    rw [hsub]
    calc ∑ i ∈ S_ball, flo (blowupPt B n i)
        ≤ ∑ _i ∈ S_ball, (1 : ℝ) := Finset.sum_le_sum fun _ _ => radBump_le_one _ _ _ _
      _ = (S_ball.card : ℝ) := by simp
  have hnum_le : num ≤ blowupEmpSum B n fhi := by
    unfold blowupEmpSum num; rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hKpos.le)
    let S_ball := Finset.univ.filter (fun i : Fin (B.N n) =>
      ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤ B.r n)
    calc (S_ball.card : ℝ)
        = ∑ _i ∈ S_ball, (1 : ℝ) := by simp
      _ = ∑ i ∈ S_ball, fhi (blowupPt B n i) := Finset.sum_congr rfl fun i hi => by
          simp only [S_ball, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
            stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
          have h1 : ‖stereo (B.z n) U h (blowupPt B n i) - (B.z n : Amb d)‖ ≤ B.r n := by
            rw [hst_i]; exact hi
          have hle2 : ‖blowupPt B n i - 0‖ ≤ ρ_lim + 2 * η := by
            rw [sub_zero]; linarith [hout_sub _ h1]
          exact (radBump_eq_one (0 : Ed d) (r₁ := ρ_lim + 2 * η) (r₂ := ρ_lim + 5 / 2 * η)
            (by linarith) hle2).symm
      _ ≤ ∑ i : Fin (B.N n), fhi (blowupPt B n i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => radBump_nonneg _ _ _ _
  let den : ℝ := (B.N n : ℝ) * (sigma d (Metric.closedBall (B.z n) (B.r n))).toReal /
    KAnom d (B.N n) (B.x n)
  obtain ⟨hden_le, hden_ge⟩ := blowup_den_bounds hd B n hρ_lo hρ_hi hη_pos hη_small hρ_dist hwt_n hout_sub hvol_ball
  have hden_pos : 0 < den := lt_of_lt_of_le (by
    have : 0 < ρ_lim - η := by linarith
    positivity) hden_ge
  have hratio_eq : capRatio d (B.N n) (B.x n) (B.z n) (B.r n) = num / den := by
    unfold capRatio; dsimp [num, den]; field_simp [hKpos.ne']
  have hnum_lo_val : (99 / 100 : ℝ) * ((sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * V1)) ≤ num := by
    rw [Real.dist_eq] at hflo_n
    linarith [(abs_lt.mp hflo_n).1, hflo_ge, hnum_ge]
  have hnum_hi_val : num ≤ (sphereArea d)⁻¹ * ((ρ_lim + 3 * η) ^ d * V1) +
      (sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * V1) / 100 := by
    rw [Real.dist_eq] at hfhi_n
    linarith [(abs_lt.mp hfhi_n).2, hfhi_le, hnum_le]
  have hratio_gt : (2 / 3 : ℝ) < capRatio d (B.N n) (B.x n) (B.z n) (B.r n) := by
    rw [hratio_eq, lt_div_iff₀ hden_pos]
    have h1 : (2 / 3 : ℝ) * den ≤ (2 / 3 : ℝ) * ((sphereArea d)⁻¹ * ((ρ_lim + η) ^ d * V1)) := by gcongr
    have h2 : (5 / 6 : ℝ) * (ρ_lim + η) ^ d < (ρ_lim - 3 * η) ^ d := by
      rw [div_pow] at hpow_lo
      exact (lt_div_iff₀ (pow_pos (by linarith) d)).mp hpow_lo
    have h3 : (2 / 3 : ℝ) * ((ρ_lim + η) ^ d) < (99 / 100 : ℝ) * ((ρ_lim - 3 * η) ^ d) := by
      have hp : 0 < (ρ_lim + η) ^ d := pow_pos (by linarith) d
      linarith
    have h4 : (2 / 3 : ℝ) * ((sphereArea d)⁻¹ * ((ρ_lim + η) ^ d * V1)) <
        (99 / 100 : ℝ) * ((sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * V1)) := by
      have hfac : 0 < (sphereArea d)⁻¹ * V1 := mul_pos hρ_pos hV1_pos
      have hm := mul_lt_mul_of_pos_left h3 hfac
      linarith
    linarith
  have hratio_lt : capRatio d (B.N n) (B.x n) (B.z n) (B.r n) < 3 / 2 := by
    rw [hratio_eq, div_lt_iff₀ hden_pos]
    have h1 : (3 / 2 : ℝ) * ((sphereArea d)⁻¹ * ((99 / 100 : ℝ) * ((ρ_lim - η) ^ d * V1))) ≤
        (3 / 2 : ℝ) * den := by gcongr
    have h2 : (ρ_lim + 3 * η) ^ d < (7 / 6 : ℝ) * (ρ_lim - η) ^ d := by
      rw [div_pow] at hpow_hi
      exact (div_lt_iff₀ (pow_pos (by linarith) d)).mp hpow_hi
    have h3 : (ρ_lim - 3 * η) ^ d ≤ (ρ_lim - η) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    have h4 : (ρ_lim + 3 * η) ^ d + (ρ_lim - 3 * η) ^ d / 100 <
        (3 / 2 : ℝ) * ((99 / 100 : ℝ) * (ρ_lim - η) ^ d) := by
      have hp : 0 < (ρ_lim - η) ^ d := pow_pos (by linarith) d
      linarith
    have h5 : (sphereArea d)⁻¹ * ((ρ_lim + 3 * η) ^ d * V1) +
        (sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * V1) / 100 <
        (3 / 2 : ℝ) * ((sphereArea d)⁻¹ * ((99 / 100 : ℝ) * ((ρ_lim - η) ^ d * V1))) := by
      have hfac : 0 < (sphereArea d)⁻¹ * V1 := mul_pos hρ_pos hV1_pos
      have hm := mul_lt_mul_of_pos_left h4 hfac
      linarith
    linarith
  rcases B.hcap_anom n with hlt | hgt <;> linarith

/-- Helper: given `blowupMeasure hd B = (sphereArea d)⁻¹ • volume`, derive a contradiction with
`B.hcap_anom` by sandwiching `capRatio` at a large index `n`. -/
private lemma blowup_capRatio_contradiction {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (B : BlowupSeq d s)
    (hμ_eq : blowupMeasure hd B = ENNReal.ofReal (sphereArea d)⁻¹ • volume) : False := by
  have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
  have : Nontrivial (Ed d) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => by
    have := congr_fun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
    simp at this⟩⟩
  have hρ_pos : 0 < (sphereArea d)⁻¹ := inv_pos.mpr (sphereArea_pos d)
  let ρseq : ℕ → ℝ := fun n => B.r n / hAnom d (B.N n) (B.x n)
  have hρ_bdd : ∀ n : ℕ, (7 / 8 : ℝ) ≤ ρseq n ∧ ρseq n ≤ 17 / 16 := fun n => by
    have hh := hAnom_pos (by have := B.hN n; omega) (B.x n)
    exact ⟨((le_div_iff₀ hh).mpr (B.hr_lo n).le), (div_le_iff₀ hh).mpr (B.hr_hi n)⟩
  obtain ⟨ρ_lim, hρ_lim⟩ := exists_tendsto_of_bdd_uf (a := ρseq) (M := 2)
    (Filter.Eventually.of_forall fun n => abs_le.mpr ⟨by linarith [(hρ_bdd n).1], by linarith [(hρ_bdd n).2]⟩)
  have hρ_lo : (7 / 8 : ℝ) ≤ ρ_lim := ge_of_tendsto hρ_lim (Filter.Eventually.of_forall fun n => (hρ_bdd n).1)
  have hρ_hi : ρ_lim ≤ 17 / 16 := le_of_tendsto hρ_lim (Filter.Eventually.of_forall fun n => (hρ_bdd n).2)
  have hcont_lo : ContinuousAt (fun η : ℝ => ((ρ_lim - 3 * η) / (ρ_lim + η)) ^ d) 0 :=
    (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.add continuousAt_id) (by simp; linarith)).pow d)
  have hcont_hi : ContinuousAt (fun η : ℝ => ((ρ_lim + 3 * η) / (ρ_lim - η)) ^ d) 0 :=
    (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (by simp; linarith)).pow d)
  have hval_lo : ((ρ_lim - 3 * (0 : ℝ)) / (ρ_lim + 0)) ^ d = 1 := by
    rw [mul_zero, sub_zero, add_zero, div_self (by linarith), one_pow]
  have hval_hi : ((ρ_lim + 3 * (0 : ℝ)) / (ρ_lim - 0)) ^ d = 1 := by
    rw [mul_zero, add_zero, sub_zero, div_self (by linarith), one_pow]
  obtain ⟨δ₁, hδ₁, hη₁⟩ := Metric.continuousAt_iff.mp hcont_lo (1 / 6) (by norm_num)
  obtain ⟨δ₂, hδ₂, hη₂⟩ := Metric.continuousAt_iff.mp hcont_hi (1 / 6) (by norm_num)
  let η : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (1 / 16)
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hη_d1 : dist η 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hη_d2 : dist η 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hη_small : η ≤ 1 / 16 := min_le_right _ _
  have hpow_lo : (5 / 6 : ℝ) < ((ρ_lim - 3 * η) / (ρ_lim + η)) ^ d := by
    have h1 := hη₁ hη_d1; rw [Real.dist_eq, hval_lo] at h1; linarith [(abs_lt.mp h1).1]
  have hpow_hi : ((ρ_lim + 3 * η) / (ρ_lim - η)) ^ d < 7 / 6 := by
    have h1 := hη₂ hη_d2; rw [Real.dist_eq, hval_hi] at h1; linarith [(abs_lt.mp h1).2]
  let flo : C_c(Ed d, ℝ) := radBumpCc (0 : Ed d) (r₁ := ρ_lim - 3 * η) (r₂ := ρ_lim - 2 * η) (by linarith)
  let fhi : C_c(Ed d, ℝ) := radBumpCc (0 : Ed d) (r₁ := ρ_lim + 2 * η) (r₂ := ρ_lim + 5 / 2 * η) (by linarith)
  have hV1_pos : 0 < (volume (Metric.ball (0 : Ed d) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let V1 : ℝ := (volume (Metric.ball (0 : Ed d) 1)).toReal
  have hvol_ball : ∀ r : ℝ, 0 < r → (volume (Metric.ball (0 : Ed d) r)).toReal = r ^ d * V1 := fun r hr => by
    have h1 : volume (Metric.ball (0 : Ed d) r) = ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : Ed d) 1) := by
      rw [Measure.addHaar_ball volume 0 hr.le]
      simp only [Ed, finrank_euclideanSpace, Fintype.card_fin]
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
  have hflo_ge : (sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * V1) ≤
      ∫ w : Ed d, flo w ∂(blowupMeasure hd B) := by
    rw [hμ_eq, integral_smul_measure, ENNReal.toReal_ofReal hρ_pos.le, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
    rw [← hvol_ball (ρ_lim - 3 * η) (by linarith)]
    calc (volume (Metric.ball (0 : Ed d) (ρ_lim - 3 * η))).toReal
        = ∫ w : Ed d, (Metric.ball (0 : Ed d) (ρ_lim - 3 * η)).indicator (fun _ => (1 : ℝ)) w := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      _ ≤ ∫ w : Ed d, flo w := integral_mono
          ((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball)
          (flo.continuous.integrable_of_hasCompactSupport flo.hasCompactSupport) fun w => by
            by_cases hw : w ∈ Metric.ball (0 : Ed d) (ρ_lim - 3 * η)
            · rw [Set.indicator_of_mem hw]
              have hw_le : ‖w - 0‖ ≤ ρ_lim - 3 * η := by
                have h1 := Metric.mem_ball.mp hw; rw [dist_eq_norm] at h1; exact h1.le
              exact (radBump_eq_one (0 : Ed d) (r₁ := ρ_lim - 3 * η) (r₂ := ρ_lim - 2 * η) (by linarith) hw_le).ge
            · rw [Set.indicator_of_notMem hw]; exact radBump_nonneg _ _ _ _
  have hfhi_le : ∫ w : Ed d, fhi w ∂(blowupMeasure hd B) ≤
      (sphereArea d)⁻¹ * ((ρ_lim + 3 * η) ^ d * V1) := by
    rw [hμ_eq, integral_smul_measure, ENNReal.toReal_ofReal hρ_pos.le, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
    rw [← hvol_ball (ρ_lim + 3 * η) (by linarith)]
    calc ∫ w : Ed d, fhi w
        ≤ ∫ w : Ed d, (Metric.ball (0 : Ed d) (ρ_lim + 3 * η)).indicator (fun _ => (1 : ℝ)) w :=
          integral_mono (fhi.continuous.integrable_of_hasCompactSupport fhi.hasCompactSupport)
            ((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball)
            fun w => by
              by_cases hw : w ∈ Metric.ball (0 : Ed d) (ρ_lim + 3 * η)
              · rw [Set.indicator_of_mem hw]; exact radBump_le_one _ _ _ _
              · rw [Set.indicator_of_notMem hw]
                have hge : ρ_lim + 3 * η ≤ ‖w - 0‖ := by
                  simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hw
                exact (radBump_eq_zero (0 : Ed d) (r₁ := ρ_lim + 2 * η) (r₂ := ρ_lim + 5 / 2 * η)
                  (by linarith) (by linarith)).le
      _ = (volume (Metric.ball (0 : Ed d) (ρ_lim + 3 * η))).toReal := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hε_gap : 0 < (sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * V1) / 100 := by
    have : 0 < ρ_lim - 3 * η := by linarith
    positivity
  have hev_flo := (Metric.tendsto_nhds.mp (tendsto_blowupEmpSum hd B flo))
    ((sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * V1) / 100) hε_gap
  have hev_fhi := (Metric.tendsto_nhds.mp (tendsto_blowupEmpSum hd B fhi))
    ((sphereArea d)⁻¹ * ((ρ_lim - 3 * η) ^ d * V1) / 100) hε_gap
  have hev_ρ := (Metric.tendsto_nhds.mp hρ_lim) (η / 2) (by positivity)
  have hev_h : ∀ᶠ n in atTop,
      hAnom d (B.N n) (B.x n) ≤ 1 / 16 ∧
      Real.sqrt (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * 4 / 4) ≤ 1 + η / 4 ∧
      (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * 4 / 4) ^ (-(d : ℝ)) ≥ 99 / 100 := by
    have ht1 : Tendsto (fun t : ℝ => Real.sqrt (1 + t ^ 2 * 4 / 4)) (nhds 0) (nhds 1) := by
      have hc : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2 * 4 / 4)) :=
        Real.continuous_sqrt.comp (continuous_const.add ((continuous_id.pow 2).mul continuous_const |>.div_const 4))
      simpa using hc.tendsto 0
    have ht2 : Tendsto (fun t : ℝ => (1 + t ^ 2 * 4 / 4) ^ (-(d : ℝ))) (nhds 0) (nhds 1) := by
      have hc : Continuous (fun t : ℝ => (1 + t ^ 2 * 4 / 4) ^ (-(d : ℝ))) :=
        (continuous_const.add ((continuous_id.pow 2).mul continuous_const |>.div_const 4)).rpow_const
          fun t => Or.inl (by positivity : 1 + t ^ 2 * 4 / 4 ≠ 0)
      simpa using hc.tendsto 0
    have h1 : ∀ᶠ n in atTop, hAnom d (B.N n) (B.x n) ≤ 1 / 16 :=
      ((Metric.tendsto_nhds.mp B.hh_zero) (1 / 16) (by norm_num)).mono fun n hn => by
        rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := B.hN n; omega) (B.x n))] at hn; exact hn.le
    have h2 : ∀ᶠ n in atTop, Real.sqrt (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * 4 / 4) ≤ 1 + η / 4 :=
      ((Metric.tendsto_nhds.mp (ht1.comp B.hh_zero)) (η / 4) (by positivity)).mono fun n hn => by
        rw [Real.dist_eq] at hn; dsimp only [Function.comp_apply] at hn; linarith [(abs_lt.mp hn).2]
    have h3 : ∀ᶠ n in atTop, (1 + (hAnom d (B.N n) (B.x n)) ^ 2 * 4 / 4) ^ (-(d : ℝ)) ≥ 99 / 100 :=
      ((Metric.tendsto_nhds.mp (ht2.comp B.hh_zero)) (1 / 100) (by norm_num)).mono fun n hn => by
        rw [Real.dist_eq] at hn; dsimp only [Function.comp_apply] at hn; linarith [(abs_lt.mp hn).1]
    exact h1.and (h2.and h3)
  obtain ⟨n, hflo_n, hfhi_n, hρ_n, hh16, hbw_n, hwt_n⟩ :=
    (hev_flo.and (hev_fhi.and (hev_ρ.and (blowupUF_le_atTop hev_h)))).exists
  have hρ_dist : |B.r n / hAnom d (B.N n) (B.x n) - ρ_lim| < η / 2 := by
    simpa [Real.dist_eq, ρseq] using hρ_n
  exact blowup_capRatio_contradiction_at_n hd B hρ_lo hρ_hi hη_pos hη_small hV1_pos hvol_ball
    hpow_lo hpow_hi n hflo_ge hfhi_le hflo_n hfhi_n hρ_dist hh16 hbw_n hwt_n

/-- Main Theorem of §3, §7, §8: `KAnom d N x` is uniformly bounded across all global Riesz
minimizers `x : Fin N → S d`, and `hAnom d N x ≤ C_h * h0 d N` (§8). -/
theorem KAnom_bdd {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ K_max : ℝ, 1 ≤ K_max ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
        KAnom d N x ≤ K_max ∧ hAnom d N x ≤ K_max ^ ((1 : ℝ) / (d : ℝ)) * h0 d N := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hK_bdd_raw : ∃ K_max : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d),
      IsMinimizer d s N x → KAnom d N x ≤ K_max := by
    by_contra hunbdd
    obtain ⟨B⟩ := exists_blowupSeq_of_unbdd hd hs0 hsd hunbdd
    have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
    have : IsLocallyFiniteMeasure (blowupMeasure hd B) := inferInstance
    let α : ℝ := (d : ℝ) - s
    have hα0 : 0 < α := by dsimp [α]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    have hρ_pos : 0 < (sphereArea d)⁻¹ := inv_pos.mpr (sphereArea_pos d)
    obtain ⟨M_F, hMF_pos, hF_bd, hF_cons⟩ := F_blowup_global_bound hd hs_gt hsd B
    -- Measurability of F_blowup
    have hF_meas : AEStronglyMeasurable (F_blowup hd hs_gt hsd B) volume := by
      have hcov : (Set.univ : Set (Ed d)) = ⋃ k : ℕ, Metric.ball (0 : Ed d) ((k : ℝ) + 4) := by
        ext u; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
        obtain ⟨k, hk⟩ := exists_nat_gt ‖u‖; exact ⟨k, by linarith⟩
      rw [← Measure.restrict_univ (μ := (volume : Measure (Ed d))), hcov, aestronglyMeasurable_iUnion_iff]
      intro k
      have hk4 : 4 ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine (tendsto_Fpot_L1_ball hd hs_gt hsd B hk4).1.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      exact (hF_cons hk4 u (Metric.ball_subset_closedBall hu)).2.symm
    -- Support contact a.e. w.r.t. blowupMeasure hd B
    have hcontact : ∀ᵐ y ∂(blowupMeasure hd B),
        Tendsto (fun ε : ℝ => (volume (Metric.ball y ε)).toReal⁻¹ *
          ∫ u in Metric.ball y ε, F_blowup hd hs_gt hsd B u)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hae_supp : ∀ᵐ y ∂(blowupMeasure hd B), y ∈ measSupp (blowupMeasure hd B) :=
        mem_ae_iff.mpr (measure_compl_measSupp (blowupMeasure hd B))
      filter_upwards [hae_supp] with y hy_supp
      let Ly : ℝ := max 4 (‖y‖ + 2)
      have hLy4 : 4 ≤ Ly := le_max_left _ _
      have hy_ball : y ∈ Metric.ball (0 : Ed d) Ly := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_right 4 (‖y‖ + 2)]
      obtain ⟨hfin_y, hzero_y⟩ := F_lim_support_contact hd hs_gt hsd B hLy4 hy_ball hy_supp
      have havg := F_lim_ball_avg_tendsto hd hs_gt hsd B hLy4 hy_ball hfin_y
      rw [hzero_y] at havg
      refine havg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (by simpa [Metric.mem_ball, dist_zero_right] using hy_ball))] with ε ⟨_, hε_lt⟩
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun u hu => ?_
      have hu_cl : u ∈ Metric.closedBall (0 : Ed d) Ly := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hu' : ‖u - y‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        have htri : ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by have := norm_add_le (u - y) y; simpa using this
        linarith
      exact (hF_cons hLy4 u hu_cl).2.symm
    -- Apply Part3aRieszRigidity.fracOp_contact_rigidity!
    have hrig := Part3aRieszRigidity.fracOp_contact_rigidity hd hα0 hα1 hρ_pos hMF_pos
      hF_meas (fun x => (hF_bd x).1) (fun x => (hF_bd x).2)
      (fun φ hφ_cd hφ_supp => F_blowup_weak_eq hd hs_gt hsd B φ hφ_cd hφ_supp)
      hcontact
    exact blowup_capRatio_contradiction hd B hrig.2
  obtain ⟨K₀, hK₀⟩ := hK_bdd_raw
  refine ⟨max K₀ 1, le_max_right _ _, fun N hN x hmin => ?_⟩
  have hKle : KAnom d N x ≤ max K₀ 1 := (hK₀ N hN x hmin).trans (le_max_left _ _)
  refine ⟨hKle, ?_⟩
  have hh_pos : 0 < hAnom d N x := hAnom_pos (by omega) x
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpow_le : (hAnom d N x) ^ (d : ℝ) ≤ max K₀ 1 * (N : ℝ)⁻¹ := by
    rw [Real.rpow_natCast]
    have h1 : (N : ℝ) * (hAnom d N x) ^ d ≤ max K₀ 1 := hKle
    calc (hAnom d N x) ^ d = (N : ℝ)⁻¹ * ((N : ℝ) * (hAnom d N x) ^ d) := by field_simp [hN_pos.ne']
      _ ≤ (N : ℝ)⁻¹ * max K₀ 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_pos.le)
      _ = max K₀ 1 * (N : ℝ)⁻¹ := mul_comm _ _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hh_pos.le (d : ℝ)) hpow_le
    (div_nonneg zero_le_one hd_pos.le)
  rw [← Real.rpow_mul hh_pos.le, show (d : ℝ) * (1 / (d : ℝ)) = 1 by field_simp [hd_pos.ne'],
    Real.rpow_one, Real.mul_rpow (le_trans zero_le_one (le_max_right _ _)) (inv_nonneg.mpr hN_pos.le)] at hrpow
  have hinv_pow : ((N : ℝ)⁻¹) ^ ((1 : ℝ) / (d : ℝ)) = h0 d N := by
    unfold h0
    rw [Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]
    congr 1; ring
  rwa [hinv_pow] at hrpow

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3cBlowupRigidity
