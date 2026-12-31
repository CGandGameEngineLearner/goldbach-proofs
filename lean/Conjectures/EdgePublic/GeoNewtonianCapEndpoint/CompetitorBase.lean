import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotentialNear

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorBase

/-! ### Section 1: Chord Kernel, Box Geometry, `Q(u)` Bound, and Packing Bounds -/

/-- Chord-distance Newtonian kernel in microscopic equal-area coordinates. -/
def chordK (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ) (u v : Ed d) : ℝ :=
  ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ^ (-((d : ℝ) - 1))

lemma chordK_symm (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ) (u v : Ed d) :
    chordK d hd U R u v = chordK d hd U R v u := by
  unfold chordK; rw [norm_sub_rev]

lemma chordK_nonneg (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ) (u v : Ed d) :
    0 ≤ chordK d hd U R u v :=
  Real.rpow_nonneg (norm_nonneg _) _

lemma chordK_self_eq_zero {d : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ) (u : Ed d) :
    chordK d hd U R u u = 0 := by
  unfold chordK
  have hne : -((d : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [sub_self, norm_zero, Real.zero_rpow hne]

lemma boxSet_eq_extBox (d : ℕ) (z0 : Ed d) (W : ℝ) :
    boxSet d z0 W = extBox d z0 W := rfl

/-- Tighter half-radius containment: every `u ∈ boxSet d z0 W` lies within `(d * W) / 2` of `boxCenter`. -/
lemma boxSet_subset_closedBall_half (d : ℕ) (hd : 1 ≤ d) (z0 : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    boxSet d z0 W ⊆ Metric.closedBall (boxCenter d z0 W) ((d : ℝ) * W / 2) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hW2_nn : 0 ≤ (W / 2) ^ 2 := sq_nonneg (W / 2)
  have hsq : ‖u - boxCenter d z0 W‖ ^ 2 ≤ ((d : ℝ) * W / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(u - boxCenter d z0 W).ofLp i‖ ^ 2 ≤ (W / 2) ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_abs]
      have hcoord : (u - boxCenter d z0 W).ofLp i = u.ofLp i - (z0.ofLp i + W / 2) := rfl
      rw [hcoord]
      have habs : |u.ofLp i - (z0.ofLp i + W / 2)| ≤ W / 2 :=
        abs_le.mpr ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin d, ‖(u - boxCenter d z0 W).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, (W / 2) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * (W / 2) ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * (W / 2) ^ 2 := mul_le_mul_of_nonneg_right hd_sq hW2_nn
      _ = ((d : ℝ) * W / 2) ^ 2 := by ring
  have hr_nn : 0 ≤ (d : ℝ) * W / 2 := by positivity
  nlinarith [norm_nonneg (u - boxCenter d z0 W)]

lemma boxSet_subset_ball_quarter {d : ℕ} (hd : 2 ≤ d) (z0 : Ed d) {W R : ℝ}
    (hW : 0 < W) (hbox_R : ‖boxCenter d z0 W‖ + 4 * ((d : ℝ) * W) ≤ R / 4) :
    boxSet d z0 W ⊆ Metric.ball 0 (R / 4) := by
  intro u hu
  rw [Metric.mem_ball, dist_zero_right]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : ‖u - boxCenter d z0 W‖ ≤ (d : ℝ) * W := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d z0 hW.le hu
  have htri := norm_add_le (u - boxCenter d z0 W) (boxCenter d z0 W)
  rw [sub_add_cancel] at htri
  nlinarith

lemma chordK_aestronglyMeasurable {d : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R : ℝ} (hR : 0 < R) {S : Set (Ed d)} (hSm : MeasurableSet S)
    (hS : S ⊆ Metric.ball 0 (R / 2)) (u : Ed d) :
    AEStronglyMeasurable (fun v : Ed d => chordK d hd U R u v) (volume.restrict S) := by
  have hcont : ContinuousOn (eaMicro d hd U R) S :=
    (eaMicro_contDiffOn d hd U hR).continuousOn.mono (hS.trans (Metric.ball_subset_ball (by linarith)))
  have hae : AEMeasurable (eaMicro d hd U R) (volume.restrict S) := hcont.aemeasurable hSm
  have hmeas_g : Measurable (fun w : E d => ‖eaMicro d hd U R u - w‖ ^ (-((d : ℝ) - 1))) :=
    ((continuous_const.sub continuous_id).norm.measurable).pow_const _
  exact (hmeas_g.comp_aemeasurable hae).aestronglyMeasurable

lemma shortK1_chord_aestronglyMeasurable {d : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R : ℝ} (hR : 0 < R) {S : Set (Ed d)} (hSm : MeasurableSet S)
    (hS : S ⊆ Metric.ball 0 (R / 2)) (u : Ed d) :
    AEStronglyMeasurable (fun v : Ed d => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖)
      (volume.restrict S) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcont : ContinuousOn (eaMicro d hd U R) S :=
    (eaMicro_contDiffOn d hd U hR).continuousOn.mono (hS.trans (Metric.ball_subset_ball (by linarith)))
  have hae : AEMeasurable (eaMicro d hd U R) (volume.restrict S) := hcont.aemeasurable hSm
  have hmeas_g : Measurable (fun w : E d => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - w‖) :=
    (measurable_shortK hs_pos zero_lt_one).comp ((continuous_const.sub continuous_id).norm.measurable)
  exact (hmeas_g.comp_aemeasurable hae).aestronglyMeasurable

/-- Integrability and `O(W)` uniform bound for the chord-distance box potential integral `Q(u)`. -/
lemma chord_pot_Q_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_Q > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 0 < R →
      ∀ (z0 : Ed d) {W : ℝ}, 1 ≤ W → ‖boxCenter d z0 W‖ + 4 * ((d : ℝ) * W) ≤ R / 4 →
      ∀ u ∈ boxSet d z0 W,
        IntegrableOn (fun v : Ed d => chordK d hd U R u v) (boxSet d z0 W) volume ∧
        0 ≤ (∫ v in boxSet d z0 W, chordK d hd U R u v ∂volume) ∧
        (∫ v in boxSet d z0 W, chordK d hd U R u v ∂volume) ≤ C_Q * W := by
  have : NeZero d := ⟨by omega⟩
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C_int0, hC_int0_pos, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 2)
  let C_Q : ℝ := (2 : ℝ) ^ (d - 1) * Real.exp (1 / 2) * (C_int0 * (2 * (d : ℝ)))
  refine ⟨C_Q, by positivity, fun U {R} hR z0 {W} hW1 hbox_R u hu => ?_⟩
  have hW_pos : 0 < W := by linarith
  set D := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_sub4 : D ⊆ Metric.ball 0 (R / 4) := boxSet_subset_ball_quarter hd z0 hW_pos hbox_R
  have hD_sub2 : D ⊆ Metric.ball 0 (R / 2) := hD_sub4.trans (Metric.ball_subset_ball (by linarith))
  have hnorm_le : ∀ w ∈ D, ‖w‖ ≤ R / 2 := fun w hw =>
    (show ‖w‖ < R / 2 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub2 hw).le
  let L_q : ℝ := 2 * (d : ℝ) * W
  have hLq_pos : 0 < L_q := by positivity
  obtain ⟨hg_int, hg_le⟩ := hC_int0 hLq_pos
  let K_c : ℝ := (2 : ℝ) ^ (d - 1) * Real.exp (1 / 2)
  have hKc_pos : 0 < K_c := by positivity
  let dom : Ed d → ℝ := fun v => K_c * (‖v - u‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v - u‖ ^ 2) / (2 * L_q ^ 2)))
  have hdom_int : Integrable dom volume := (hg_int.comp_sub_right u).const_mul K_c
  have hdom_val : ∫ v : Ed d, dom v ∂volume ≤ C_Q * W := by
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (2 * L_q ^ 2))) u]
    calc K_c * ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (2 * L_q ^ 2)) ∂volume
        ≤ K_c * (C_int0 * L_q) := mul_le_mul_of_nonneg_left hg_le hKc_pos.le
      _ = C_Q * W := by dsimp [K_c, L_q, C_Q]; ring
  have hpt : ∀ v ∈ D, ‖chordK d hd U R u v‖ ≤ dom v := fun v hv => by
    rw [Real.norm_eq_abs, abs_of_nonneg (chordK_nonneg d hd U R u v)]
    by_cases huv : v = u
    · subst huv; rw [chordK_self_eq_zero hd U R v]; dsimp [dom]; positivity
    · have hne : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
      have hbilip := (eaMicro_bilipschitz d hd U hR (hnorm_le u hu) (hnorm_le v hv)).1
      rw [norm_sub_rev u v] at hbilip
      have hpow_le : ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ^ (-((d : ℝ) - 1)) ≤
          ((1 / 2 : ℝ) * ‖v - u‖) ^ (-((d : ℝ) - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbilip (by linarith)
      have hpow_eq : ((1 / 2 : ℝ) * ‖v - u‖) ^ (-((d : ℝ) - 1)) =
          (2 : ℝ) ^ (d - 1) * ‖v - u‖ ^ (-((d : ℝ) - 1)) := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _), one_div, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num), inv_inv,
          show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
          Real.rpow_natCast]
      have hdist_le : ‖v - u‖ ≤ L_q := by
        have hv1 : ‖v - boxCenter d z0 W‖ ≤ (d : ℝ) * W := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d z0 hW_pos.le hv
        have hu1 : ‖u - boxCenter d z0 W‖ ≤ (d : ℝ) * W := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d z0 hW_pos.le hu
        have htri := norm_sub_le (v - boxCenter d z0 W) (u - boxCenter d z0 W)
        rw [sub_sub_sub_cancel_right] at htri
        dsimp [L_q]; linarith
      have hexp1 : 1 ≤ Real.exp (1 / 2) * Real.exp (-(‖v - u‖ ^ 2) / (2 * L_q ^ 2)) := by
        rw [← Real.exp_add]; refine Real.one_le_exp ?_
        have hsq : ‖v - u‖ ^ 2 ≤ L_q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
        have hdiv : ‖v - u‖ ^ 2 / (2 * L_q ^ 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rw [neg_div]; linarith
      unfold chordK
      calc ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ^ (-((d : ℝ) - 1))
          ≤ (2 : ℝ) ^ (d - 1) * ‖v - u‖ ^ (-((d : ℝ) - 1)) := hpow_le.trans_eq hpow_eq
        _ ≤ ((2 : ℝ) ^ (d - 1) * ‖v - u‖ ^ (-((d : ℝ) - 1))) *
              (Real.exp (1 / 2) * Real.exp (-(‖v - u‖ ^ 2) / (2 * L_q ^ 2))) :=
            le_mul_of_one_le_right (by positivity) hexp1
        _ = dom v := by dsimp [dom, K_c]; ring
  have hint : IntegrableOn (fun v => chordK d hd U R u v) D volume :=
    hdom_int.integrableOn.mono' (chordK_aestronglyMeasurable hd U hR hDm hD_sub2 u)
      ((ae_restrict_iff' hDm).mpr (Eventually.of_forall hpt))
  refine ⟨hint, setIntegral_nonneg hDm fun v _ => chordK_nonneg d hd U R u v, ?_⟩
  have hle1 : ∫ v in D, chordK d hd U R u v ∂volume ≤ ∫ v in D, dom v ∂volume :=
    setIntegral_mono_on hint hdom_int.integrableOn hDm fun v hv => by
      have := hpt v hv
      rwa [Real.norm_eq_abs, abs_of_nonneg (chordK_nonneg d hd U R u v)] at this
  have hle2 : ∫ v in D, dom v ∂volume ≤ ∫ v : Ed d, dom v ∂volume :=
    setIntegral_le_integral hdom_int (Eventually.of_forall fun v => by dsimp [dom]; positivity)
  exact (hle1.trans hle2).trans hdom_val

/-- Integrability and `O(1)` uniform bound for the short-range `L = 1` chord kernel integral on `D`. -/
lemma chordK_short1_integral_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_s1 > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 0 < R →
      ∀ (z0 : Ed d) {W : ℝ}, 1 ≤ W → ‖boxCenter d z0 W‖ + 4 * ((d : ℝ) * W) ≤ R / 4 →
      ∀ u ∈ boxSet d z0 W,
        IntegrableOn (fun v : Ed d => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖)
          (boxSet d z0 W) volume ∧
        0 ≤ (∫ v in boxSet d z0 W, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume) ∧
        (∫ v in boxSet d z0 W, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume) ≤ C_s1 := by
  have : NeZero d := ⟨by omega⟩
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_int0, hC_int0_pos, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 8)
  let K_s : ℝ := C_sg * (2 : ℝ) ^ (d - 1)
  refine ⟨K_s * C_int0, by positivity, fun U {R} hR z0 {W} hW1 hbox_R u hu => ?_⟩
  set D := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_sub2 : D ⊆ Metric.ball 0 (R / 2) :=
    (boxSet_subset_ball_quarter hd z0 (by linarith) hbox_R).trans (Metric.ball_subset_ball (by linarith))
  have hnorm_le : ∀ w ∈ D, ‖w‖ ≤ R / 2 := fun w hw =>
    (show ‖w‖ < R / 2 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub2 hw).le
  obtain ⟨hg_int, hg_le⟩ := hC_int0 zero_lt_one
  let dom : Ed d → ℝ := fun v => K_s * (‖v - u‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v - u‖ ^ 2) / (8 * (1 : ℝ) ^ 2)))
  have hdom_int : Integrable dom volume := (hg_int.comp_sub_right u).const_mul K_s
  have hdom_val : ∫ v : Ed d, dom v ∂volume ≤ K_s * C_int0 := by
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * (1 : ℝ) ^ 2))) u]
    exact (mul_le_mul_of_nonneg_left hg_le (by positivity)).trans_eq (by ring)
  have hae_ne : ∀ᵐ v ∂(volume.restrict D), v ≠ u := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]
    rw [Measure.restrict_apply (measurableSet_singleton u)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton u)
  have hpt : ∀ᵐ v ∂(volume.restrict D),
      ‖shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖‖ ≤ dom v := by
    filter_upwards [hae_ne, ae_restrict_mem hDm] with v huv hv
    rw [Real.norm_eq_abs, abs_of_nonneg (shortK_nonneg hs_pos zero_lt_one _)]
    have hne : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have hbilip := (eaMicro_bilipschitz d hd U hR (hnorm_le u hu) (hnorm_le v hv)).1
    rw [norm_sub_rev u v] at hbilip
    have hpos : 0 < ‖eaMicro d hd U R u - eaMicro d hd U R v‖ := lt_of_lt_of_le (by positivity) hbilip
    have hsg := hC_sg 1 zero_lt_one _ hpos
    have hpow_le : ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ^ (-((d : ℝ) - 1)) ≤
        (2 : ℝ) ^ (d - 1) * ‖v - u‖ ^ (-((d : ℝ) - 1)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hbilip (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _), one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv,
        show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
        Real.rpow_natCast]
    have hexp_le : Real.exp (-(‖eaMicro d hd U R u - eaMicro d hd U R v‖ ^ 2) / (2 * 1 ^ 2)) ≤
        Real.exp (-(‖v - u‖ ^ 2) / (8 * 1 ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ((1 / 2 : ℝ) * ‖v - u‖) ^ 2 ≤ ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbilip 2
      nlinarith
    calc shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖
        ≤ C_sg * ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ^ (-((d : ℝ) - 1)) *
            Real.exp (-(‖eaMicro d hd U R u - eaMicro d hd U R v‖ ^ 2) / (2 * 1 ^ 2)) := hsg
      _ ≤ C_sg * ((2 : ℝ) ^ (d - 1) * ‖v - u‖ ^ (-((d : ℝ) - 1))) *
            Real.exp (-(‖v - u‖ ^ 2) / (8 * 1 ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC_sg_pos.le) hexp_le (Real.exp_pos _).le (by positivity)
      _ = dom v := by dsimp [dom, K_s]; ring
  have hint : IntegrableOn (fun v => shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖) D volume :=
    hdom_int.integrableOn.mono' (shortK1_chord_aestronglyMeasurable hd U hR hDm hD_sub2 u) hpt
  refine ⟨hint, setIntegral_nonneg hDm fun v _ => shortK_nonneg hs_pos zero_lt_one _, ?_⟩
  have hle1 : ∫ v in D, shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R u - eaMicro d hd U R v‖ ∂volume ≤
      ∫ v in D, dom v ∂volume :=
    integral_mono_ae hint hdom_int.integrableOn (hpt.mono fun v hv => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (shortK_nonneg hs_pos zero_lt_one _)] at hv)
  exact (hle1.trans (setIntegral_le_integral hdom_int (Eventually.of_forall fun v => by dsimp [dom]; positivity))).trans hdom_val

/-- Packing helper: tiny half-open cubes centered at `c_sep`-separated points are pairwise disjoint. -/
private lemma sep_cubes_disjoint {d M : ℕ} (hd : 2 ≤ d) {c_sep : ℝ} (hc_sep : 0 < c_sep)
    {pts : Fin M → Ed d} (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (F : Finset (Fin M)) :
    let h : ℝ := c_sep / (2 * (d : ℝ))
    let cube : Fin M → Set (Ed d) := fun p =>
      boxSet d (WithLp.toLp 2 (fun i : Fin d => (pts p).ofLp i - h / 2)) h
    PairwiseDisjoint (F : Set (Fin M)) cube := by
  intro h cube p _ q _ hpq
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  rw [Function.onFun, Set.disjoint_left]
  intro y hyp hyq
  have hcoord : ∀ i : Fin d, |(pts p - pts q).ofLp i| ≤ h := fun i => by
    have hp1 := (hyp i).1; have hp2 := (hyp i).2
    have hq1 := (hyq i).1; have hq2 := (hyq i).2
    change (pts p).ofLp i - h / 2 ≤ y.ofLp i at hp1
    change y.ofLp i < (pts p).ofLp i - h / 2 + h at hp2
    change (pts q).ofLp i - h / 2 ≤ y.ofLp i at hq1
    change y.ofLp i < (pts q).ofLp i - h / 2 + h at hq2
    rw [PiLp.sub_apply, abs_le]; constructor <;> linarith
  have hnorm_le : ‖pts p - pts q‖ ≤ (d : ℝ) * h := by
    have hsq : ‖pts p - pts q‖ ^ 2 ≤ ((d : ℝ) * h) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
        nlinarith
      calc ∑ i : Fin d, ‖(pts p - pts q).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, h ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = (d : ℝ) * h ^ 2 := by simp
        _ ≤ (d : ℝ) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hd_sq (sq_nonneg h)
        _ = ((d : ℝ) * h) ^ 2 := by ring
    nlinarith [norm_nonneg (pts p - pts q), mul_nonneg hd_pos.le hh_pos.le]
  have hdh : (d : ℝ) * h = c_sep / 2 := by dsimp [h]; field_simp [hd_pos.ne']
  linarith [hsep p q hpq]

/-- Packing bound: a `c_sep`-separated point set has at most `C_dens * W^d` points in `boxSet d z0 W`. -/
lemma boxSet_card_le_of_sep (d : ℕ) (hd : 2 ≤ d) {c_sep : ℝ} (hc_sep : 0 < c_sep) :
    ∃ C_dens > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (z0 : Ed d) {W : ℝ}, 1 ≤ W →
        letI := Classical.decPred (fun p : Fin M => pts p ∈ boxSet d z0 W)
        ((Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z0 W)).card : ℝ) ≤ C_dens * W ^ d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let h : ℝ := c_sep / (2 * (d : ℝ))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  let C_dens : ℝ := (1 + h) ^ d / h ^ d
  refine ⟨C_dens, by positivity, fun M pts hsep z0 {W} hW1 => ?_⟩
  classical
  let F := Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z0 W)
  let cube : Fin M → Set (Ed d) := fun p =>
    boxSet d (WithLp.toLp 2 (fun i : Fin d => (pts p).ofLp i - h / 2)) h
  let z_big : Ed d := WithLp.toLp 2 (fun i : Fin d => z0.ofLp i - h / 2)
  let B_big : Set (Ed d) := boxSet d z_big (W + h)
  have hdisj := sep_cubes_disjoint hd hc_sep hsep F
  have hsub : (⋃ p ∈ F, cube p) ⊆ B_big := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨p, hp, hyp⟩ := hy
    have hpD : pts p ∈ boxSet d z0 W := (Finset.mem_filter.mp hp).2
    intro i
    have h1 := (hyp i).1; have h2 := (hyp i).2
    change (pts p).ofLp i - h / 2 ≤ y.ofLp i at h1
    change y.ofLp i < (pts p).ofLp i - h / 2 + h at h2
    change z0.ofLp i - h / 2 ≤ y.ofLp i ∧ y.ofLp i < (z0.ofLp i - h / 2) + (W + h)
    exact ⟨by linarith [(hpD i).1], by linarith [(hpD i).2]⟩
  have hmeas_sum : (∑ p ∈ F, volume (cube p)) ≤ volume B_big := by
    rw [← measure_biUnion_finset hdisj (fun p _ => measurableSet_boxSet d _ h)]
    exact measure_mono hsub
  have hW_big_nn : 0 ≤ W + h := by linarith
  have hB_fin : volume B_big ≠ ⊤ := by
    rw [volume_boxSet_ennreal d z_big hW_big_nn]; exact ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono hB_fin hmeas_sum
  rw [volume_boxSet_ennreal d z_big hW_big_nn, ENNReal.toReal_ofReal (pow_nonneg hW_big_nn d),
    ENNReal.toReal_sum (fun p _ => by rw [volume_boxSet_ennreal d _ hh_pos.le]; exact ENNReal.ofReal_ne_top)] at hto
  have hsum_eq : ∑ p ∈ F, (volume (cube p)).toReal = (F.card : ℝ) * h ^ d := by
    have hterm : ∀ p ∈ F, (volume (cube p)).toReal = h ^ d := fun p _ => by
      rw [volume_boxSet_ennreal d _ hh_pos.le, ENNReal.toReal_ofReal (pow_nonneg hh_pos.le d)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hto
  have hWh : (W + h) ^ d ≤ (1 + h) ^ d * W ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hW_big_nn (by nlinarith) d
  have hdiv : (F.card : ℝ) ≤ C_dens * W ^ d := by
    dsimp [C_dens]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hh_pos d)]
    exact hto.trans hWh
  have hcard_eq : (Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z0 W)).card = F.card :=
    congr_arg Finset.card (by ext p; simp [F])
  simpa only [hcard_eq] using hdiv

/-- Uniform `O(1)` discrete sum bound for the short-range `L = 1` chord kernel over a `c_sep`-separated set. -/
lemma sum_sep_shortK1_bound (d : ℕ) (hd : 2 ≤ d) {c_sep : ℝ} (hc_sep : 0 < c_sep) :
    ∃ C_s2 > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 0 < R →
      ∀ (M : ℕ) (pts : Fin M → Ed d),
        (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
        ∀ (z0 : Ed d) {W : ℝ}, 1 ≤ W → ‖boxCenter d z0 W‖ + 4 * ((d : ℝ) * W) ≤ R / 4 →
        ∀ p : Fin M, pts p ∈ boxSet d z0 W →
          letI := Classical.decPred (fun q : Fin M => pts q ∈ boxSet d z0 W)
          (∑ q ∈ Finset.univ.filter (fun q : Fin M => pts q ∈ boxSet d z0 W),
            if p = q then 0 else shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) ≤ C_s2 := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_ep, hC_ep_pos, hC_ep⟩ := rpow_mul_exp_neg_sq_le (by norm_num : (0 : ℝ) < 32) (d - 1)
  obtain ⟨C_int0, hC_int0_pos, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 32)
  let h : ℝ := c_sep / (2 * (d : ℝ))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  let K_pt : ℝ := C_sg * (c_sep / 2) ^ (-((d : ℝ) - 1))
  let C_s2 : ℝ := K_pt * (Real.exp ((c_sep / 4) ^ 2 / 8) * (C_ep * C_int0) / h ^ d)
  refine ⟨C_s2, by positivity, fun U {R} hR M pts hsep z0 {W} hW1 hbox_R p hp => ?_⟩
  classical
  set D := boxSet d z0 W
  have hD_sub2 : D ⊆ Metric.ball 0 (R / 2) :=
    (boxSet_subset_ball_quarter hd z0 (by linarith) hbox_R).trans (Metric.ball_subset_ball (by linarith))
  have hnorm_le : ∀ w ∈ D, ‖w‖ ≤ R / 2 := fun w hw =>
    (show ‖w‖ < R / 2 by simpa [Metric.mem_ball, dist_zero_right] using hD_sub2 hw).le
  let F := Finset.univ.filter (fun q : Fin M => pts q ∈ D)
  obtain ⟨hg_int, hg_le⟩ := hC_int0 zero_lt_one
  let f_g : Ed d → ℝ := fun y => Real.exp (-(‖y - pts p‖ ^ 2) / 16)
  have hfg_dom : ∀ᵐ y : Ed d ∂volume, ‖f_g y‖ ≤ C_ep * (‖y - pts p‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖y - pts p‖ ^ 2) / (32 * (1 : ℝ) ^ 2))) := by
    have hae_ne : ∀ᵐ y : Ed d ∂volume, y ≠ pts p := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton (pts p)
    filter_upwards [hae_ne] with y hy
    have hpos : 0 < ‖y - pts p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsplit : Real.exp (-(‖y - pts p‖ ^ 2) / 16) =
        Real.exp (-(‖y - pts p‖ ^ 2) / 32) * Real.exp (-(‖y - pts p‖ ^ 2) / (32 * (1 : ℝ) ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow_mul : ‖y - pts p‖ ^ (d - 1) * ‖y - pts p‖ ^ (-((d : ℝ) - 1)) = 1 := by
      rw [Real.rpow_neg hpos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast, mul_inv_cancel₀ (pow_pos hpos _).ne']
    calc Real.exp (-(‖y - pts p‖ ^ 2) / 16)
        = (‖y - pts p‖ ^ (d - 1) * Real.exp (-(‖y - pts p‖ ^ 2) / 32)) *
            (‖y - pts p‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖y - pts p‖ ^ 2) / (32 * (1 : ℝ) ^ 2))) := by
          rw [hsplit]; linear_combination -Real.exp (-(‖y - pts p‖ ^ 2) / 32) *
            Real.exp (-(‖y - pts p‖ ^ 2) / (32 * (1 : ℝ) ^ 2)) * hpow_mul
      _ ≤ C_ep * (‖y - pts p‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖y - pts p‖ ^ 2) / (32 * (1 : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right (hC_ep ‖y - pts p‖ (norm_nonneg _)) (by positivity)
  have hfg_int : Integrable f_g volume :=
    ((hg_int.comp_sub_right (pts p)).const_mul C_ep).mono'
      ((Real.continuous_exp.comp (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const 16)).aestronglyMeasurable)
      hfg_dom
  have hfg_val : ∫ y : Ed d, f_g y ∂volume ≤ C_ep * C_int0 := by
    have hle := integral_mono_ae hfg_int ((hg_int.comp_sub_right (pts p)).const_mul C_ep)
      (hfg_dom.mono fun y hy => by rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hy)
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (32 * (1 : ℝ) ^ 2))) (pts p)] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hg_le hC_ep_pos.le).trans_eq (by ring))
  let cube : Fin M → Set (Ed d) := fun q =>
    boxSet d (WithLp.toLp 2 (fun i : Fin d => (pts q).ofLp i - h / 2)) h
  have hdisj := sep_cubes_disjoint hd hc_sep hsep F
  have hterm_exp : ∀ q ∈ F,
      h ^ d * Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) ≤
        Real.exp ((c_sep / 4) ^ 2 / 8) * ∫ y in cube q, f_g y ∂volume := fun q _ => by
    have hc_vol : volume.real (cube q) = h ^ d := volume_boxSet d _ hh_pos.le
    have hc_fin : volume (cube q) ≠ ⊤ := by rw [volume_boxSet_ennreal d _ hh_pos.le]; exact ENNReal.ofReal_ne_top
    have hpt_y : ∀ y ∈ cube q,
        Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) ≤ Real.exp ((c_sep / 4) ^ 2 / 8) * f_g y := fun y hy => by
      dsimp only [f_g]
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hyq : ‖y - pts q‖ ≤ c_sep / 4 := by
        have hcb := boxSet_subset_closedBall_half d (by omega)
          (WithLp.toLp 2 (fun i : Fin d => (pts q).ofLp i - h / 2)) hh_pos.le hy
        have hcent : boxCenter d (WithLp.toLp 2 (fun i : Fin d => (pts q).ofLp i - h / 2)) h = pts q := by
          ext i; change (pts q).ofLp i - h / 2 + h / 2 = (pts q).ofLp i; ring
        rw [hcent, Metric.mem_closedBall, dist_eq_norm] at hcb
        have hdh : (d : ℝ) * h / 2 = c_sep / 4 := by dsimp [h]; field_simp [hd_pos.ne']; ring
        linarith
      have htri : ‖y - pts p‖ ≤ ‖pts q - pts p‖ + c_sep / 4 := by
        have h1 := norm_add_le (y - pts q) (pts q - pts p)
        rw [sub_add_sub_cancel] at h1; linarith
      have hsq : ‖y - pts p‖ ^ 2 ≤ 2 * ‖pts p - pts q‖ ^ 2 + 2 * (c_sep / 4) ^ 2 := by
        have hsq1 : ‖y - pts p‖ ^ 2 ≤ (‖pts q - pts p‖ + c_sep / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        rw [norm_sub_rev (pts q) (pts p)] at hsq1
        nlinarith [sq_nonneg (‖pts p - pts q‖ - c_sep / 4)]
      linarith
    calc h ^ d * Real.exp (-(‖pts p - pts q‖ ^ 2) / 8)
        = ∫ _y in cube q, Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) ∂volume := by
          rw [setIntegral_const, smul_eq_mul, hc_vol]
      _ ≤ ∫ y in cube q, (Real.exp ((c_sep / 4) ^ 2 / 8) * f_g y) ∂volume :=
          setIntegral_mono_on (integrableOn_const hc_fin) (hfg_int.integrableOn.const_mul _)
            (measurableSet_boxSet d _ h) hpt_y
      _ = Real.exp ((c_sep / 4) ^ 2 / 8) * ∫ y in cube q, f_g y ∂volume := integral_const_mul _ _
  have hsum_exp : ∑ q ∈ F, Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) ≤
      Real.exp ((c_sep / 4) ^ 2 / 8) * (C_ep * C_int0) / h ^ d := by
    rw [le_div_iff₀ (pow_pos hh_pos d), mul_comm, Finset.mul_sum]
    calc ∑ q ∈ F, h ^ d * Real.exp (-(‖pts p - pts q‖ ^ 2) / 8)
        ≤ ∑ q ∈ F, (Real.exp ((c_sep / 4) ^ 2 / 8) * ∫ y in cube q, f_g y ∂volume) :=
          Finset.sum_le_sum hterm_exp
      _ = Real.exp ((c_sep / 4) ^ 2 / 8) * ∑ q ∈ F, ∫ y in cube q, f_g y ∂volume := by rw [← Finset.mul_sum]
      _ = Real.exp ((c_sep / 4) ^ 2 / 8) * ∫ y in (⋃ q ∈ F, cube q), f_g y ∂volume := by
          rw [integral_biUnion_finset F (fun _ _ => measurableSet_boxSet d _ h) hdisj (fun _ _ => hfg_int.integrableOn)]
      _ ≤ Real.exp ((c_sep / 4) ^ 2 / 8) * ∫ y : Ed d, f_g y ∂volume :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hfg_int (Eventually.of_forall fun _ => (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ ≤ Real.exp ((c_sep / 4) ^ 2 / 8) * (C_ep * C_int0) :=
          mul_le_mul_of_nonneg_left hfg_val (Real.exp_pos _).le
  have hterm_sk : ∀ q ∈ F,
      (if p = q then 0 else shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖) ≤
        K_pt * Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) := fun q hq => by
    split_ifs with hpq
    · positivity
    · have hqD : pts q ∈ D := (Finset.mem_filter.mp hq).2
      have hbilip := (eaMicro_bilipschitz d hd U hR (hnorm_le (pts p) hp) (hnorm_le (pts q) hqD)).1
      have hge_sep : c_sep / 2 ≤ ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ := by
        have := hsep p q hpq; linarith
      have hpos : 0 < ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ := lt_of_lt_of_le (half_pos hc_sep) hge_sep
      have hsg := hC_sg 1 zero_lt_one _ hpos
      have hpow_le : ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ ^ (-((d : ℝ) - 1)) ≤
          (c_sep / 2) ^ (-((d : ℝ) - 1)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hc_sep) hge_sep (by linarith)
      have hexp_le : Real.exp (-(‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ ^ 2) / (2 * 1 ^ 2)) ≤
          Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((1 / 2 : ℝ) * ‖pts p - pts q‖) ^ 2 ≤ ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hbilip 2
        nlinarith
      calc shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖
          ≤ C_sg * ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ ^ (-((d : ℝ) - 1)) *
              Real.exp (-(‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖ ^ 2) / (2 * 1 ^ 2)) := hsg
        _ ≤ (C_sg * (c_sep / 2) ^ (-((d : ℝ) - 1))) * Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC_sg_pos.le) hexp_le (Real.exp_pos _).le (by positivity)
  have hF_eq : Finset.univ.filter (fun q : Fin M => pts q ∈ boxSet d z0 W) = F := by
    ext q; simp [F, D]
  rw [hF_eq]
  calc (∑ q ∈ F, if p = q then 0 else shortK ((d : ℝ) - 1) 1 ‖eaMicro d hd U R (pts p) - eaMicro d hd U R (pts q)‖)
      ≤ ∑ q ∈ F, K_pt * Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) := Finset.sum_le_sum hterm_sk
    _ = K_pt * ∑ q ∈ F, Real.exp (-(‖pts p - pts q‖ ^ 2) / 8) := by rw [← Finset.mul_sum]
    _ ≤ C_s2 := mul_le_mul_of_nonneg_left hsum_exp (by positivity)

/-! ### Section 2: Exact Spherical Minimizer Energy Comparison -/

/-- Helper: surjectivity of `chartEquiv` from `F_ch` onto `I_in`. -/
private lemma chartPts_surj_Iin {d N : ℕ} (hd : 2 ≤ d) (hN1 : 1 ≤ N)
    (U : E d ≃ₗᵢ[ℝ] E d) (x : Fin N → Sphere d) {D : Set (Ed d)}
    (hD_sub : D ⊆ Metric.ball 0 (R_scale d N / 4))
    {j : Fin N} (hj_sph : x j ∈ eaMicroSph d N hd U D) :
    ∃ p : Fin (chartCard d hd U N x),
      chartPts d hd U N x p ∈ D ∧ (chartEquiv d hd U N x p).1 = j := by
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos hN1
  obtain ⟨v, ⟨u, huD, rfl⟩, hxj_eq⟩ := hj_sph
  have hu4 : ‖u‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub huD
  have hRu : ‖R⁻¹ • u‖ < 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 4) := mul_lt_mul_of_pos_left hu4 (inv_pos.mpr hR)
      _ = 1 / 4 := by field_simp [hR.ne']
  have hU_eq : U.symm (x j).1 = eaChart0 d hd (R⁻¹ • u) := by
    rw [← hxj_eq]; unfold eaUnit; exact U.symm_apply_apply _
  have hRu_half : ‖R⁻¹ • u‖ ≤ 1 / 2 := by linarith
  have h0_pos : 0 < (U.symm (x j).1).ofLp 0 := by
    rw [hU_eq, eaChart0_coord_zero]
    have hr : rSq d hd (R⁻¹ • u) ≤ 1 / 4 := by
      have := rSq_le_norm_sq d hd (R⁻¹ • u); nlinarith [norm_nonneg (R⁻¹ • u)]
    have hth : |(R⁻¹ • u).ofLp ⟨d - 1, by omega⟩| ≤ 1 / 2 := (abs_last_le_norm d hd (R⁻¹ • u)).trans hRu_half
    have hcos : 0 < Real.cos ((R⁻¹ • u).ofLp ⟨d - 1, by omega⟩) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hth).1, Real.pi_gt_three],
        by linarith [(abs_le.mp hth).2, Real.pi_gt_three]⟩
    exact mul_pos (Real.sqrt_pos.mpr (by linarith)) hcos
  have hinv_eq : eaChart0Inv d hd (U.symm (x j).1) = R⁻¹ • u := by
    rw [hU_eq]; exact eaChart0Inv_eaChart0 d hd hRu_half
  have hj_mem : j ∈ chartIdx d hd U N x :=
    (mem_chartIdx_iff d hd U N x j).mpr ⟨h0_pos, by rw [hinv_eq]; exact hRu⟩
  let p : Fin (chartCard d hd U N x) := (chartEquiv d hd U N x).symm ⟨j, hj_mem⟩
  refine ⟨p, ?_, by simp [p]⟩
  have hp_eq : (chartEquiv d hd U N x p).1 = j := by simp [p]
  have hea : eaUnit d hd U (R⁻¹ • chartPts d hd U N x p) = eaUnit d hd U (R⁻¹ • u) := by
    rw [chartPts_eaUnit d N hd hN1 U x p, hp_eq, ← hxj_eq]
  have hch_lt : ‖R⁻¹ • chartPts d hd U N x p‖ ≤ 1 / 2 := by
    have h1 := chartPts_norm_lt d N hd hN1 U x p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖chartPts d hd U N x p‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left h1.le (inv_nonneg.mpr hR.le)
      _ = 1 / 4 := by field_simp [hR.ne']
      _ ≤ 1 / 2 := by norm_num
  have hbil := (eaUnit_bilipschitz d hd U
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hch_lt)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖R⁻¹ • u‖ ≤ 1 / 2 by linarith))).1
  rw [hea, sub_self, norm_zero] at hbil
  have hsmul_eq : R⁻¹ • chartPts d hd U N x p = R⁻¹ • u :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  have hu_eq : chartPts d hd U N x p = u := by
    have := congr_arg (fun w : Ed d => R • w) hsmul_eq
    simpa [smul_smul, mul_inv_cancel₀ hR.ne'] using this
  exact hu_eq ▸ huD

/-- Exact spherical competitor comparison for any `m`-point injective replacement `z_rep` inside `D`:
subtracting the constant Newton shell potential and the box background yields an exact comparison
of `E_box_chord + 2 * eucSigned(extPot)`. -/
theorem competitor_energy_comparison {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d) (z_D : Ed d) {W : ℝ} (_hW : 0 < W)
    (hD_sub : boxSet d z_D W ⊆ Metric.ball 0 (R_scale d N / 4))
    {m : ℕ}
    (hm : m = (letI := Classical.decPred (fun p : Fin (chartCard d hd U N x) =>
        chartPts d hd U N x p ∈ boxSet d z_D W);
      (Finset.univ.filter (fun p => chartPts d hd U N x p ∈ boxSet d z_D W)).card))
    (z_rep : Fin m → Ed d) (hz_inj : Function.Injective z_rep)
    (hz_mem : ∀ i : Fin m, z_rep i ∈ boxSet d z_D W) :
    E_box_chord d hd U (R_scale d N) (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W) +
      2 * eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W)
        (extPot d N hd U x (boxSet d z_D W)) ≤
    E_box_chord d hd U (R_scale d N) m z_rep (ρ_sph d) (boxSet d z_D W) +
      2 * eucSigned d m z_rep (ρ_sph d) (boxSet d z_D W) (extPot d N hd U x (boxSet d z_D W)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos hN1
  set D := boxSet d z_D W
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hD_sub2 : D ⊆ Metric.ball 0 (R / 2) := hD_sub.trans (Metric.ball_subset_ball (by linarith))
  let D_sph : Set (Sphere d) := eaMicroSph d N hd U D
  have hDsph_m : MeasurableSet D_sph := measurableSet_eaMicroSph d N hd hN1 U hDm hD_sub2
  let I_in : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => x j ∈ D_sph)
  let I_out : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => x j ∉ D_sph)
  let F_ch : Finset (Fin (chartCard d hd U N x)) :=
    Finset.univ.filter (fun p => chartPts d hd U N x p ∈ D)
  have hch_mem_in : ∀ p ∈ F_ch, (chartEquiv d hd U N x p).1 ∈ I_in := fun p hp => by
    have hpD : chartPts d hd U N x p ∈ D := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    change (x (chartEquiv d hd U N x p).1).1 ∈ eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' D)
    rw [← chartPts_eaUnit d N hd hN1 U x p]
    exact ⟨R⁻¹ • chartPts d hd U N x p, ⟨chartPts d hd U N x p, hpD, rfl⟩, rfl⟩
  have hbij_ch : F_ch.card = I_in.card := by
    refine Finset.card_bij (fun p _ => (chartEquiv d hd U N x p).1) hch_mem_in
      (fun p₁ _ p₂ _ heq => (chartEquiv d hd U N x).injective (Subtype.ext heq))
      (fun j hj => by
        obtain ⟨p, hpD, hpj⟩ := chartPts_surj_Iin hd hN1 U x hD_sub (Finset.mem_filter.mp hj).2
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpD⟩, hpj⟩)
  have hm_eq : I_in.card = m := by
    rw [hm, ← hbij_ch]
  let e_in : {j : Fin N // j ∈ I_in} ≃ Fin m := I_in.equivFin.trans (finCongr hm_eq)
  let y_rep : Fin m → Sphere d := fun i => eaUnitSphere d hd U (R⁻¹ • z_rep i)
  have hy_rep_val : ∀ i : Fin m, (y_rep i).1 = eaUnit d hd U (R⁻¹ • z_rep i) := fun i => by
    apply eaUnitSphere_val_of_le
    have h1 : ‖z_rep i‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub (hz_mem i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖z_rep i‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left h1.le (inv_nonneg.mpr hR.le)
      _ = 1 / 4 := by field_simp [hR.ne']
      _ ≤ 1 / 2 := by norm_num
  have hy_rep_mem : ∀ i : Fin m, y_rep i ∈ D_sph := fun i => by
    change (y_rep i).1 ∈ eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' D)
    rw [hy_rep_val i]
    exact ⟨R⁻¹ • z_rep i, ⟨z_rep i, hz_mem i, rfl⟩, rfl⟩
  have hy_rep_inj : Function.Injective y_rep := fun i₁ i₂ heq => by
    have hval : eaUnit d hd U (R⁻¹ • z_rep i₁) = eaUnit d hd U (R⁻¹ • z_rep i₂) := by
      rw [← hy_rep_val i₁, ← hy_rep_val i₂, heq]
    have hmem : ∀ i : Fin m, R⁻¹ • z_rep i ∈ Metric.closedBall (0 : Ed d) (1 / 2) := fun i => by
      have h1 : ‖z_rep i‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub (hz_mem i)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      calc R⁻¹ * ‖z_rep i‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left h1.le (inv_nonneg.mpr hR.le)
        _ = 1 / 4 := by field_simp [hR.ne']
        _ ≤ 1 / 2 := by norm_num
    have hbil := (eaUnit_bilipschitz d hd U (hmem i₁) (hmem i₂)).1
    rw [hval, sub_self, norm_zero] at hbil
    have hzero : R⁻¹ • z_rep i₁ = R⁻¹ • z_rep i₂ :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    have hz_eq : z_rep i₁ = z_rep i₂ := by
      have := congr_arg (fun w : Ed d => R • w) hzero
      simpa [smul_smul, mul_inv_cancel₀ hR.ne'] using this
    exact hz_inj hz_eq
  let y : Fin N → Sphere d := fun j => if hj : j ∈ I_in then y_rep (e_in ⟨j, hj⟩) else x j
  have hy_inj : Function.Injective y := fun j₁ j₂ heq => by
    by_cases h₁ : j₁ ∈ I_in <;> by_cases h₂ : j₂ ∈ I_in
    · simp only [y, h₁, h₂, ↓reduceDIte] at heq
      exact congr_arg Subtype.val (e_in.injective (hy_rep_inj heq))
    · simp only [y, h₁, h₂, ↓reduceDIte] at heq
      have hin : x j₂ ∈ D_sph := heq ▸ hy_rep_mem (e_in ⟨j₁, h₁⟩)
      exact absurd (by simp [I_in, hin]) h₂
    · simp only [y, h₁, h₂, ↓reduceDIte] at heq
      have hin : x j₁ ∈ D_sph := heq.symm ▸ hy_rep_mem (e_in ⟨j₂, h₂⟩)
      exact absurd (by simp [I_in, hin]) h₁
    · simp only [y, h₁, h₂, ↓reduceDIte] at heq
      exact hx.1 heq
  let K : Sphere d → Sphere d → ℝ := fun ζ η => (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1))
  have hK_symm : ∀ ζ η, K ζ η = K η ζ := fun ζ η => by dsimp [K]; rw [norm_sub_rev]
  have hK_scale : ∀ ζ η, K ζ η = R ^ (-((d : ℝ) - 1)) * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) := fun ζ η => by
    dsimp [K]; rw [Real.mul_rpow hR.le (norm_nonneg _)]
  have hcost_le : (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else K (x i) (x j)) ≤
      ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else K (y i) (y j) := by
    have hmin := hx.2 y hy_inj
    have hmul := mul_le_mul_of_nonneg_left hmin (Real.rpow_nonneg hR.le (-((d : ℝ) - 1)))
    unfold newtonCost at hmul
    have hrew : ∀ (z : Fin N → Sphere d),
        R ^ (-((d : ℝ) - 1)) * (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖(z i).1 - (z j).1‖ ^ (-((d : ℝ) - 1))) =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else K (z i) (z j) := fun z => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> [simp; exact (hK_scale (z i) (z j)).symm]
    rwa [hrew x, hrew y] at hmul
  have hsplit_sum : ∀ (z : Fin N → Sphere d),
      (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else K (z i) (z j)) =
      (∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then 0 else K (z i) (z j)) +
      2 * (∑ i ∈ I_in, ∑ j ∈ I_out, K (z i) (z j)) +
      (∑ i ∈ I_out, ∑ j ∈ I_out, if i = j then 0 else K (z i) (z j)) := fun z => by
    have huniv : ∀ (g : Fin N → ℝ), ∑ i : Fin N, g i = (∑ i ∈ I_in, g i) + ∑ i ∈ I_out, g i := fun g => by
      have hdisj : Disjoint I_in I_out := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hun : I_in ∪ I_out = Finset.univ := by
        ext j; simp only [I_in, I_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [← Finset.sum_union hdisj, hun]
    rw [huniv (fun i => ∑ j : Fin N, if i = j then 0 else K (z i) (z j))]
    simp_rw [huniv (fun j => if _ = j then 0 else K (z _) (z j))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ I_in, ∑ j ∈ I_out, if i = j then 0 else K (z i) (z j)) =
        ∑ i ∈ I_in, ∑ j ∈ I_out, K (z i) (z j) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        have hne : i ≠ j := fun h => (Finset.mem_filter.mp hj).2 (h ▸ (Finset.mem_filter.mp hi).2)
        simp only [hne, ↓reduceIte]
    have h2 : (∑ i ∈ I_out, ∑ j ∈ I_in, if i = j then 0 else K (z i) (z j)) =
        ∑ i ∈ I_in, ∑ j ∈ I_out, K (z i) (z j) := by
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        have hne : i ≠ j := fun h => (Finset.mem_filter.mp hi).2 (h.symm ▸ (Finset.mem_filter.mp hj).2)
        simp only [hne, ↓reduceIte]
        exact hK_symm (z i) (z j), Finset.sum_comm]
    rw [h1, h2]; ring
  rw [hsplit_sum x, hsplit_sum y] at hcost_le
  have hout_eq : (∑ i ∈ I_out, ∑ j ∈ I_out, if i = j then 0 else K (y i) (y j)) =
      ∑ i ∈ I_out, ∑ j ∈ I_out, if i = j then 0 else K (x i) (x j) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      have hi' : i ∉ I_in := fun h => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp h).2
      have hj' : j ∉ I_in := fun h => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).2
      simp only [y, hi', hj', ↓reduceDIte]
  have hy_io : (∑ i ∈ I_in, ∑ j ∈ I_out, K (y i) (y j)) =
      ∑ i ∈ I_in, ∑ j ∈ I_out, K (y i) (x j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      have hj' : j ∉ I_in := fun h => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).2
      simp only [y, hj', ↓reduceDIte]
  rw [hout_eq, hy_io] at hcost_le
  have hmain_sph : (∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then 0 else K (x i) (x j)) +
      2 * (∑ i ∈ I_in, ∑ j ∈ I_out, K (x i) (x j)) ≤
      (∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then 0 else K (y i) (y j)) +
      2 * (∑ i ∈ I_in, ∑ j ∈ I_out, K (y i) (x j)) := by linarith
  have hshell : ∀ ζ : Sphere d,
      (N : ℝ) * (∫ η in D_sph, K ζ η ∂(σ d)) + (N : ℝ) * (∫ η in D_sphᶜ, K ζ η ∂(σ d)) =
        (N : ℝ) * R ^ (-((d : ℝ) - 1)) := fun ζ => by
    have hin := newton_shell_inner hd (norm_sphere_val ζ).le
    have hK_int : Integrable (fun η : Sphere d => K ζ η) (σ d) := by
      simpa only [hK_scale] using hin.1.const_mul (R ^ (-((d : ℝ) - 1)))
    have hK_val : ∫ η : Sphere d, K ζ η ∂(σ d) = R ^ (-((d : ℝ) - 1)) := by
      simp_rw [hK_scale]; rw [integral_const_mul, hin.2, mul_one]
    rw [← mul_add, integral_add_compl hDsph_m hK_int, hK_val]
  have hbridge_int : ∀ u ∈ D,
      (N : ℝ) * (∫ η in D_sph, K (eaUnitSphere d hd U (R⁻¹ • u)) η ∂(σ d)) =
        ρ_sph d * ∫ v in D, chordK d hd U R u v ∂volume := fun u hu => by
    have hu4 : ‖u‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub hu
    have hRu : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hu4.le (inv_nonneg.mpr hR.le)
        _ = 1 / 4 := by field_simp [hR.ne']
        _ ≤ 1 / 2 := by norm_num
    have hval : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) :=
      eaUnitSphere_val_of_le d hd U hRu
    let g : E d → ℝ := fun w => (R * ‖eaUnit d hd U (R⁻¹ • u) - w‖) ^ (-((d : ℝ) - 1))
    have hg_meas : Measurable (fun η : Sphere d => g η.1) :=
      (((continuous_const.sub continuous_subtype_val).norm.const_mul R).measurable).pow_const _
    have hInt_eq := integral_eaMicro_eq_sigma d N hd hN1 U hDm hD_sub2 hg_meas.aestronglyMeasurable
    have hL : ∀ v : Ed d, g (eaUnit d hd U (R⁻¹ • v)) = chordK d hd U R u v := fun v => by
      dsimp only [g, chordK, eaMicro]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hR_eq : ∀ η : Sphere d, K (eaUnitSphere d hd U (R⁻¹ • u)) η = g η.1 := fun η => by
      dsimp only [K, g]; rw [hval]
    simp_rw [hR_eq]
    rw [show (∫ v in D, chordK d hd U R u v ∂volume) = ∫ v in D, g (eaUnit d hd U (R⁻¹ • v)) ∂volume from
      setIntegral_congr_fun hDm fun v _ => (hL v).symm]
    exact hInt_eq.symm
  have hLHS_id :
      E_box_chord d hd U R (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D +
        2 * eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (extPot d N hd U x D) =
      ((∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then 0 else K (x i) (x j)) +
        2 * (∑ i ∈ I_in, ∑ j ∈ I_out, K (x i) (x j)) -
        2 * (I_in.card : ℝ) * ((N : ℝ) * R ^ (-((d : ℝ) - 1)))) +
      (ρ_sph d) ^ 2 * (∫ u in D, ∫ v in D, chordK d hd U R u v ∂volume) -
      2 * ρ_sph d * (∫ u in D, extPot d N hd U x D u ∂volume) := by
    have hch_pt_eq : ∀ p ∈ F_ch,
        x (chartEquiv d hd U N x p).1 = eaUnitSphere d hd U (R⁻¹ • chartPts d hd U N x p) := fun p hp => by
      apply Subtype.ext
      have hpD : chartPts d hd U N x p ∈ D := (Finset.mem_filter.mp hp).2
      have hu4 : ‖chartPts d hd U N x p‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hD_sub hpD
      have hRu : ‖R⁻¹ • chartPts d hd U N x p‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        calc R⁻¹ * ‖chartPts d hd U N x p‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hu4.le (inv_nonneg.mpr hR.le)
          _ = 1 / 4 := by field_simp [hR.ne']
          _ ≤ 1 / 2 := by norm_num
      rw [eaUnitSphere_val_of_le d hd U hRu, chartPts_eaUnit d N hd hN1 U x p]
    have hch_K : ∀ p ∈ F_ch, ∀ q ∈ F_ch,
        chordK d hd U R (chartPts d hd U N x p) (chartPts d hd U N x q) =
          K (x (chartEquiv d hd U N x p).1) (x (chartEquiv d hd U N x q).1) := fun p _ q _ => by
      dsimp only [chordK, K, eaMicro]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
        chartPts_eaUnit d N hd hN1 U x p, chartPts_eaUnit d N hd hN1 U x q]
    have hch_pair :
        (∑ p ∈ F_ch, ∑ q ∈ F_ch, if p = q then 0 else chordK d hd U R (chartPts d hd U N x p) (chartPts d hd U N x q)) =
        ∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then 0 else K (x i) (x j) := by
      refine Finset.sum_bij (fun p _ => (chartEquiv d hd U N x p).1) hch_mem_in
        (fun p₁ _ p₂ _ h => (chartEquiv d hd U N x).injective (Subtype.ext h))
        (fun j hj => by
          obtain ⟨p, hpD, hpj⟩ := chartPts_surj_Iin hd hN1 U x hD_sub (Finset.mem_filter.mp hj).2
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpD⟩, hpj⟩)
        (fun p hp => by
          refine Finset.sum_bij (fun q _ => (chartEquiv d hd U N x q).1) hch_mem_in
            (fun q₁ _ q₂ _ h => (chartEquiv d hd U N x).injective (Subtype.ext h))
            (fun j hj => by
              obtain ⟨q, hqD, hqj⟩ := chartPts_surj_Iin hd hN1 U x hD_sub (Finset.mem_filter.mp hj).2
              exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqD⟩, hqj⟩)
            (fun q hq => by
              have hiff : p = q ↔ (chartEquiv d hd U N x p).1 = (chartEquiv d hd U N x q).1 :=
                ⟨fun h => h ▸ rfl, fun h => (chartEquiv d hd U N x).injective (Subtype.ext h)⟩
              by_cases h1 : p = q
              · simp only [h1, ↓reduceIte]
              · have h2 : (chartEquiv d hd U N x p).1 ≠ (chartEquiv d hd U N x q).1 := fun h => h1 (hiff.mpr h)
                simp only [h1, h2, ↓reduceIte]
                exact hch_K p hp q hq))
    have hch_sing :
        (∑ p ∈ F_ch, (extPot d N hd U x D (chartPts d hd U N x p) -
            ρ_sph d * ∫ v in D, chordK d hd U R (chartPts d hd U N x p) v ∂volume)) =
        (∑ i ∈ I_in, ∑ j ∈ I_out, K (x i) (x j)) -
        (I_in.card : ℝ) * ((N : ℝ) * R ^ (-((d : ℝ) - 1))) := by
      have hterm : ∀ p ∈ F_ch,
          extPot d N hd U x D (chartPts d hd U N x p) -
            ρ_sph d * ∫ v in D, chordK d hd U R (chartPts d hd U N x p) v ∂volume =
          (∑ j ∈ I_out, K (x (chartEquiv d hd U N x p).1) (x j)) - (N : ℝ) * R ^ (-((d : ℝ) - 1)) := fun p hp => by
        have hpD : chartPts d hd U N x p ∈ D := (Finset.mem_filter.mp hp).2
        have hbr := hbridge_int (chartPts d hd U N x p) hpD
        rw [← hch_pt_eq p hp] at hbr
        have hsh := hshell (x (chartEquiv d hd U N x p).1)
        have hext : extPot d N hd U x D (chartPts d hd U N x p) =
            (∑ j ∈ I_out, K (x (chartEquiv d hd U N x p).1) (x j)) -
            (N : ℝ) * ∫ η in D_sphᶜ, K (x (chartEquiv d hd U N x p).1) η ∂(σ d) := by
          unfold extPot extPotSph
          rw [chartPts_eaUnit d N hd hN1 U x p]
        rw [hext, ← hbr]; linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hbij_ch]
      congr 1
      have hsum_ch := sum_chartPts_eq_sphere hd hN1 U x hD_sub
        (fun w => ∑ j ∈ I_out, (R * ‖w - (x j).1‖) ^ (-((d : ℝ) - 1)))
      have hL : (∑ p ∈ F_ch, ∑ j ∈ I_out, K (x (chartEquiv d hd U N x p).1) (x j)) =
          ∑ p ∈ F_ch, ∑ j ∈ I_out, (R * ‖eaUnit d hd U (R⁻¹ • chartPts d hd U N x p) - (x j).1‖) ^ (-((d : ℝ) - 1)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by
          dsimp [K]; rw [chartPts_eaUnit d N hd hN1 U x p]
      have hR_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin N =>
          (x j).1 ∈ eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' D)),
            ∑ k ∈ I_out, (R * ‖(x j).1 - (x k).1‖) ^ (-((d : ℝ) - 1))) =
          ∑ i ∈ I_in, ∑ j ∈ I_out, K (x i) (x j) :=
        Finset.sum_congr (by ext j; simp [I_in, D_sph, eaMicroSph]; rfl) fun _ _ => rfl
      have hF_sum : (∑ p ∈ F_ch, ∑ j ∈ I_out, (R * ‖eaUnit d hd U (R⁻¹ • chartPts d hd U N x p) - (x j).1‖) ^ (-((d : ℝ) - 1))) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (chartCard d hd U N x) => chartPts d hd U N x p ∈ D),
            ∑ j ∈ I_out, (R * ‖eaUnit d hd U (R⁻¹ • chartPts d hd U N x p) - (x j).1‖) ^ (-((d : ℝ) - 1))) :=
        Finset.sum_congr (by ext p; simp [F_ch]) fun _ _ => rfl
      rw [hL, hF_sum, hsum_ch, hR_eq]
    unfold E_box_chord bivSignedOffDiag eucSigned
    have hsymm_int : ∀ q ∈ F_ch,
        (∫ v in D, chordK d hd U R v (chartPts d hd U N x q) ∂volume) =
        ∫ v in D, chordK d hd U R (chartPts d hd U N x q) v ∂volume := fun q _ => by simp_rw [chordK_symm]
    change ((∑ p ∈ F_ch, ∑ q ∈ F_ch, if p = q then 0 else chordK d hd U R (chartPts d hd U N x p) (chartPts d hd U N x q)) -
        ρ_sph d * (∑ p ∈ F_ch, ∫ v in D, chordK d hd U R (chartPts d hd U N x p) v ∂volume) -
        ρ_sph d * (∑ q ∈ F_ch, ∫ v in D, chordK d hd U R v (chartPts d hd U N x q) ∂volume) +
        (ρ_sph d) ^ 2 * ∫ u in D, ∫ v in D, chordK d hd U R u v ∂volume) +
      2 * ((∑ p ∈ F_ch, extPot d N hd U x D (chartPts d hd U N x p)) -
        ρ_sph d * ∫ u in D, extPot d N hd U x D u ∂volume) = _
    rw [Finset.sum_congr rfl hsymm_int, hch_pair]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hch_sing
    linarith
  have hRHS_id :
      E_box_chord d hd U R m z_rep (ρ_sph d) D +
        2 * eucSigned d m z_rep (ρ_sph d) D (extPot d N hd U x D) =
      ((∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then 0 else K (y i) (y j)) +
        2 * (∑ i ∈ I_in, ∑ j ∈ I_out, K (y i) (x j)) -
        2 * (I_in.card : ℝ) * ((N : ℝ) * R ^ (-((d : ℝ) - 1)))) +
      (ρ_sph d) ^ 2 * (∫ u in D, ∫ v in D, chordK d hd U R u v ∂volume) -
      2 * ρ_sph d * (∫ u in D, extPot d N hd U x D u ∂volume) := by
    have hF_rep : Finset.univ.filter (fun i : Fin m => z_rep i ∈ D) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => hz_mem i
    have hrep_K : ∀ a b : Fin m, chordK d hd U R (z_rep a) (z_rep b) = K (y_rep a) (y_rep b) := fun a b => by
      dsimp only [chordK, K, eaMicro]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hy_rep_val a, hy_rep_val b]
    have hrep_pair :
        (∑ a : Fin m, ∑ b : Fin m, if a = b then 0 else chordK d hd U R (z_rep a) (z_rep b)) =
        ∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then 0 else K (y i) (y j) := by
      refine Finset.sum_bij (fun a _ => (e_in.symm a).1) (fun a _ => (e_in.symm a).2)
        (fun a₁ _ a₂ _ h => e_in.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e_in ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun a _ => ?_)
      refine Finset.sum_bij (fun b _ => (e_in.symm b).1) (fun b _ => (e_in.symm b).2)
        (fun b₁ _ b₂ _ h => e_in.symm.injective (Subtype.ext h))
        (fun j hj => ⟨e_in ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) (fun b _ => ?_)
      have hiff : a = b ↔ (e_in.symm a).1 = (e_in.symm b).1 :=
        ⟨fun h => h ▸ rfl, fun h => e_in.symm.injective (Subtype.ext h)⟩
      have hya : y (e_in.symm a).1 = y_rep a := by
        dsimp only [y]; simp only [(e_in.symm a).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      have hyb : y (e_in.symm b).1 = y_rep b := by
        dsimp only [y]; simp only [(e_in.symm b).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      by_cases h1 : a = b
      · simp only [h1, ↓reduceIte]
      · have h2 : (e_in.symm a).1 ≠ (e_in.symm b).1 := fun h => h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceIte]
        rw [hya, hyb, hrep_K a b]
    have hrep_sing :
        (∑ a : Fin m, (extPot d N hd U x D (z_rep a) -
            ρ_sph d * ∫ v in D, chordK d hd U R (z_rep a) v ∂volume)) =
        (∑ i ∈ I_in, ∑ j ∈ I_out, K (y i) (x j)) -
        (I_in.card : ℝ) * ((N : ℝ) * R ^ (-((d : ℝ) - 1))) := by
      have hterm : ∀ a : Fin m,
          extPot d N hd U x D (z_rep a) - ρ_sph d * ∫ v in D, chordK d hd U R (z_rep a) v ∂volume =
          (∑ j ∈ I_out, K (y_rep a) (x j)) - (N : ℝ) * R ^ (-((d : ℝ) - 1)) := fun a => by
        have hbr := hbridge_int (z_rep a) (hz_mem a)
        have hsh := hshell (y_rep a)
        have hext : extPot d N hd U x D (z_rep a) =
            (∑ j ∈ I_out, K (y_rep a) (x j)) - (N : ℝ) * ∫ η in D_sphᶜ, K (y_rep a) η ∂(σ d) := by
          unfold extPot extPotSph
          rw [← hy_rep_val a]
        rw [hext, ← hbr]; linarith
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (m : ℝ) = (I_in.card : ℝ) from congr_arg Nat.cast hm_eq.symm]
      congr 1
      refine Finset.sum_bij (fun a _ => (e_in.symm a).1) (fun a _ => (e_in.symm a).2)
        (fun a₁ _ a₂ _ h => e_in.symm.injective (Subtype.ext h))
        (fun i hi => ⟨e_in ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun a _ => ?_)
      have hya : y (e_in.symm a).1 = y_rep a := by
        dsimp only [y]; simp only [(e_in.symm a).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [hya]
    unfold E_box_chord bivSignedOffDiag eucSigned
    change ((∑ a ∈ Finset.univ.filter (fun i : Fin m => z_rep i ∈ D),
          ∑ b ∈ Finset.univ.filter (fun i : Fin m => z_rep i ∈ D),
            if a = b then 0 else chordK d hd U R (z_rep a) (z_rep b)) -
        ρ_sph d * (∑ a ∈ Finset.univ.filter (fun i : Fin m => z_rep i ∈ D),
          ∫ v in D, chordK d hd U R (z_rep a) v ∂volume) -
        ρ_sph d * (∑ b ∈ Finset.univ.filter (fun i : Fin m => z_rep i ∈ D),
          ∫ v in D, chordK d hd U R v (z_rep b) ∂volume) +
        (ρ_sph d) ^ 2 * ∫ u in D, ∫ v in D, chordK d hd U R u v ∂volume) +
      2 * ((∑ a ∈ Finset.univ.filter (fun i : Fin m => z_rep i ∈ D), extPot d N hd U x D (z_rep a)) -
        ρ_sph d * ∫ u in D, extPot d N hd U x D u ∂volume) = _
    rw [hF_rep]
    have hsymm_int : ∀ b : Fin m,
        (∫ v in D, chordK d hd U R v (z_rep b) ∂volume) =
        ∫ v in D, chordK d hd U R (z_rep b) v ∂volume := fun b => by simp_rw [chordK_symm]
    rw [Finset.sum_congr rfl (fun b _ => hsymm_int b), hrep_pair]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hrep_sing
    linarith
  rw [hLHS_id, hRHS_id]; linarith

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorBase
