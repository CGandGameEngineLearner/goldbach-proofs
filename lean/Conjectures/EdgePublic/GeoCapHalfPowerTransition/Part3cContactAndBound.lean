import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bBlowupPotential

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal CompactlySupported
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2bLocalPotential
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bBlowupPotential

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3cContactAndBound

/-! ### 1. Ball-Average Kernel Dominated Bound and Support of a Regular Measure -/

/-- Helper: `1 ≤ stereoWeight h u`. -/
private lemma one_le_stereoWeight {d : ℕ} (h : ℝ) (u : Ed d) : 1 ≤ stereoWeight h u := by
  unfold stereoWeight
  have hnn : 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 := by positivity
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) := Real.sqrt_le_sqrt (by linarith)

/-- Helper: translated Euclidean ball integral of `‖u - w‖^(-s)`. -/
private lemma integrable_and_integral_norm_sub_rpow_ball {d : ℕ} {s : ℝ}
    (hsd : s < (d : ℝ)) {r : ℝ} (hr : 0 < r) (w : Ed d) :
    IntegrableOn (fun u : Ed d => ‖u - w‖ ^ (-s)) (Metric.ball w r) volume ∧
    ∫ u in Metric.ball w r, ‖u - w‖ ^ (-s) =
      r ^ ((d : ℝ) - s) * ∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-s) := by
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
  have hint : IntegrableOn (fun u : Ed d => ‖u - w‖ ^ (-s)) (Metric.ball w r) volume := by
    have h0 : Integrable ((Metric.ball (0 : Ed d) r).indicator fun v : Ed d => ‖v‖ ^ (-s)) volume :=
      (Part3aFracOp.integrableOn_norm_rpow_ball (d := d) (p := s) hsd hr).integrable_indicator measurableSet_ball
    have hcomp := ((measurePreserving_sub_right volume w).integrable_comp_emb
      (measurableEmbedding_subRight w)).mpr h0
    rw [heq_ind] at hcomp
    exact (integrable_indicator_iff measurableSet_ball).mp hcomp
  refine ⟨hint, ?_⟩
  rw [← integral_indicator measurableSet_ball, ← heq_ind]
  have hmp := (measurePreserving_sub_right volume w).integral_comp (measurableEmbedding_subRight w)
    ((Metric.ball (0 : Ed d) r).indicator fun v : Ed d => ‖v‖ ^ (-s))
  simp only [Function.comp_apply] at hmp ⊢
  rw [hmp, integral_indicator measurableSet_ball]
  exact Part3aFracOp.setIntegral_norm_rpow_ball (d := d) (p := s) hr

/-- Ball-average of the Riesz kernel `‖u - w‖ ^ (-s)` around `y` is uniformly bounded by
`C * ‖y - w‖ ^ (-s)` for all `w ≠ y` and `ε > 0` (§3). -/
lemma ball_avg_riesz_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y w : Ed d), w ≠ y → ∀ {ε : ℝ}, 0 < ε →
      IntegrableOn (fun u : Ed d => ‖u - w‖ ^ (-s)) (Metric.ball y ε) volume ∧
      (volume (Metric.ball y ε)).toReal⁻¹ * ∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s) ≤
        C * ‖y - w‖ ^ (-s) := by
  have : Nontrivial (Ed d) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => by
    have := congr_fun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
    simp at this⟩⟩
  let I1 : ℝ := ∫ v in Metric.ball (0 : Ed d) 1, ‖v‖ ^ (-s)
  let V1 : ℝ := (volume (Metric.ball (0 : Ed d) 1)).toReal
  have hV1_pos : 0 < V1 := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hI1_nn : 0 ≤ I1 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  let C : ℝ := max ((2 : ℝ) ^ s) ((3 : ℝ) ^ ((d : ℝ) - s) * (2 : ℝ) ^ s * (I1 + 1) / V1)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun y w hwy ε hε => ?_⟩
  have hvol_eq : (volume (Metric.ball y ε)).toReal = ε ^ d * V1 := by
    have h1 : volume (Metric.ball y ε) = ENNReal.ofReal (ε ^ d) * volume (Metric.ball (0 : Ed d) 1) := by
      rw [Measure.addHaar_ball volume y hε.le]
      simp only [Ed, finrank_euclideanSpace, Fintype.card_fin]
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε.le d)]
  have hvol_pos : 0 < (volume (Metric.ball y ε)).toReal := by rw [hvol_eq]; positivity
  have hball_int : IntegrableOn (fun u : Ed d => ‖u - w‖ ^ (-s)) (Metric.ball y ε) volume := by
    let R := ‖y - w‖ + ε + 1
    have hsub : Metric.ball y ε ⊆ Metric.ball w R := fun u hu => by
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      have htri : ‖u - w‖ ≤ ‖u - y‖ + ‖y - w‖ := by
        have := norm_add_le (u - y) (y - w); simpa using this
      dsimp [R]; linarith
    exact (integrable_and_integral_norm_sub_rpow_ball hsd (by positivity : 0 < R) w).1.mono_set hsub
  refine ⟨hball_int, ?_⟩
  have hdw_pos : 0 < ‖y - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy.symm)
  by_cases hfar : 2 * ε ≤ ‖y - w‖
  · have hpt : ∀ u ∈ Metric.ball y ε, ‖u - w‖ ^ (-s) ≤ (2 : ℝ) ^ s * ‖y - w‖ ^ (-s) := by
      intro u hu
      have huy : ‖u - y‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have hlow : ‖y - w‖ / 2 ≤ ‖u - w‖ := by
        have htri : ‖y - w‖ ≤ ‖y - u‖ + ‖u - w‖ := by
          have := norm_add_le (y - u) (u - w); simpa using this
        rw [norm_sub_rev y u] at htri; linarith
      calc ‖u - w‖ ^ (-s)
          ≤ (‖y - w‖ / 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
        _ = (2 : ℝ) ^ s * ‖y - w‖ ^ (-s) := by
            rw [Real.div_rpow hdw_pos.le (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have hint_le : ∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s) ≤
        (volume (Metric.ball y ε)).toReal * ((2 : ℝ) ^ s * ‖y - w‖ ^ (-s)) := by
      calc ∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s)
          ≤ ∫ _u in Metric.ball y ε, ((2 : ℝ) ^ s * ‖y - w‖ ^ (-s)) :=
            setIntegral_mono_on hball_int (integrableOn_const (hs := measure_ball_lt_top.ne))
              measurableSet_ball hpt
        _ = (volume (Metric.ball y ε)).toReal * ((2 : ℝ) ^ s * ‖y - w‖ ^ (-s)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    calc (volume (Metric.ball y ε)).toReal⁻¹ * ∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s)
        ≤ (volume (Metric.ball y ε)).toReal⁻¹ *
            ((volume (Metric.ball y ε)).toReal * ((2 : ℝ) ^ s * ‖y - w‖ ^ (-s))) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)
      _ = (2 : ℝ) ^ s * ‖y - w‖ ^ (-s) := by field_simp [hvol_pos.ne']
      _ ≤ C * ‖y - w‖ ^ (-s) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hdw_pos.le _)
  · push Not at hfar
    have hsub : Metric.ball y ε ⊆ Metric.ball w (3 * ε) := fun u hu => by
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      have htri : ‖u - w‖ ≤ ‖u - y‖ + ‖y - w‖ := by
        have := norm_add_le (u - y) (y - w); simpa using this
      linarith
    obtain ⟨hint_3ε, heval_3ε⟩ := integrable_and_integral_norm_sub_rpow_ball hsd (by positivity : 0 < 3 * ε) w
    have hmono : ∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s) ≤ (3 * ε) ^ ((d : ℝ) - s) * I1 := by
      rw [← heval_3ε]
      exact setIntegral_mono_set hint_3ε (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (Eventually.of_forall hsub)
    have hε_rpow : ε ^ (-s) ≤ (2 : ℝ) ^ s * ‖y - w‖ ^ (-s) := by
      have h1 : (‖y - w‖ / 2) ^ (-s) ≥ ε ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [Real.div_rpow hdw_pos.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm] at h1
      exact h1
    have hpow_simp : (ε ^ d)⁻¹ * (3 * ε) ^ ((d : ℝ) - s) = (3 : ℝ) ^ ((d : ℝ) - s) * ε ^ (-s) := by
      rw [Real.mul_rpow (by norm_num) hε.le, ← Real.rpow_natCast ε d, ← Real.rpow_neg hε.le,
        mul_comm ((3 : ℝ) ^ _), ← mul_assoc, ← Real.rpow_add hε, mul_comm]
      congr 2; ring
    calc (volume (Metric.ball y ε)).toReal⁻¹ * ∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s)
        ≤ (ε ^ d * V1)⁻¹ * ((3 * ε) ^ ((d : ℝ) - s) * I1) := by
          rw [hvol_eq]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((ε ^ d)⁻¹ * (3 * ε) ^ ((d : ℝ) - s)) * (I1 / V1) := by ring
      _ = (3 : ℝ) ^ ((d : ℝ) - s) * ε ^ (-s) * (I1 / V1) := by rw [hpow_simp]
      _ ≤ (3 : ℝ) ^ ((d : ℝ) - s) * ((2 : ℝ) ^ s * ‖y - w‖ ^ (-s)) * ((I1 + 1) / V1) := by
          gcongr; linarith
      _ = ((3 : ℝ) ^ ((d : ℝ) - s) * (2 : ℝ) ^ s * (I1 + 1) / V1) * ‖y - w‖ ^ (-s) := by ring
      _ ≤ C * ‖y - w‖ ^ (-s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hdw_pos.le _)

/-- Topological support of a measure on `Ed d`. -/
def measSupp {d : ℕ} (μ : Measure (Ed d)) : Set (Ed d) :=
  {y : Ed d | ∀ δ : ℝ, 0 < δ → 0 < μ (Metric.ball y δ)}

lemma isClosed_measSupp {d : ℕ} (μ : Measure (Ed d)) : IsClosed (measSupp μ) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  simp only [measSupp, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, le_zero_iff] at hy
  obtain ⟨δ, hδ, hzero⟩ := hy
  refine ⟨δ, hδ, fun z hz => ?_⟩
  simp only [measSupp, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, le_zero_iff]
  have hrad : 0 < δ - dist z y := sub_pos.mpr (Metric.mem_ball.mp hz)
  refine ⟨δ - dist z y, hrad, le_antisymm ?_ bot_le⟩
  calc μ (Metric.ball z (δ - dist z y))
      ≤ μ (Metric.ball y δ) := measure_mono fun w hw => by
        rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w z y]
    _ = 0 := hzero

/-- On second-countable `Ed d`, the complement of `measSupp μ` has `μ`-measure zero. -/
lemma measure_compl_measSupp {d : ℕ} (μ : Measure (Ed d)) : μ (measSupp μ)ᶜ = 0 := by
  have hopen_cov : ∀ y ∈ (measSupp μ)ᶜ, ∃ U : Set (Ed d), IsOpen U ∧ y ∈ U ∧ μ U = 0 := by
    intro y hy
    simp only [measSupp, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, le_zero_iff] at hy
    obtain ⟨δ, hδ, hzero⟩ := hy
    exact ⟨Metric.ball y δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, hzero⟩
  choose U hU_open hU_mem hU_zero using fun y : ((measSupp μ)ᶜ : Set (Ed d)) => hopen_cov y.1 y.2
  have hcov : (measSupp μ)ᶜ ⊆ ⋃ y : ((measSupp μ)ᶜ : Set (Ed d)), U y :=
    fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hU_mem ⟨y, hy⟩⟩
  obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hsub : (measSupp μ)ᶜ ⊆ ⋃ y ∈ t, U y := by rw [ht_cov]; exact hcov
  refine le_antisymm ?_ bot_le
  calc μ (measSupp μ)ᶜ ≤ μ (⋃ y ∈ t, U y) := measure_mono hsub
    _ ≤ ∑' y : t, μ (U y.1) := by
        rw [Set.biUnion_eq_iUnion]
        have : Countable t := ht_cnt.to_subtype
        exact measure_iUnion_le _
    _ = 0 := by simp [hU_zero]

/-! ### 2. Global Limit Potential, Support Contact, and Global Boundedness (§3) -/

/-- Global blow-up limit potential `F_blowup(x)` obtained from the window `L = max 4 (‖x‖ + 2)`. -/
noncomputable def F_blowup {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s) (x : Ed d) : ℝ :=
  F_lim hd hs_gt hsd B (le_max_left 4 (‖x‖ + 2)) x

/-- Nonnegativity of measurable-set integrals of `F_lim` inside `ball 0 L`. -/
lemma F_lim_setIntegral_nonneg {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {L : ℝ} (hL : 4 ≤ L) {E : Set (Ed d)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Metric.ball (0 : Ed d) L) :
    0 ≤ ∫ u in E, F_lim hd hs_gt hsd B hL u := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨hint_L, ht_L1⟩ := tendsto_Fpot_L1_ball hd hs_gt hsd B hL
  obtain ⟨Cnr, _, hnear⟩ := Fnear_integrable_and_integral_le hd hs0 hsd
  obtain ⟨Cfb, _, hfar⟩ := Ffar_abs_le_on_ball hd hs_gt hsd
  have hsmall : ∀ᶠ n in atTop, 4 * L * hAnom d (B.N n) (B.x n) ≤ 1 := by
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp B.hh_zero) ((4 * L)⁻¹) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun n hn => ?_⟩
    have hlt := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := B.hN n; omega) (B.x n))] at hlt
    have h4L : 0 < 4 * L := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt h4L
    rw [mul_inv_cancel₀ h4L.ne'] at hmul
    linarith
  by_contra hneg; push Not at hneg
  let ε : ℝ := -(∫ u in E, F_lim hd hs_gt hsd B hL u) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hev := ((Metric.tendsto_nhds.mp ht_L1) ε hε).and (blowupUF_le_atTop hsmall)
  obtain ⟨n, hn, hsm⟩ := hev.exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _)] at hn
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  let Fn : Ed d → ℝ := fun u =>
    Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h u)
  have hFn_int : IntegrableOn Fn (Metric.ball (0 : Ed d) L) volume := by
    have hnr := (hnear (B.N n) (by have := B.hN n; omega) (B.x n) (B.z n) U hU
      (L := L) (R_cut := 4 * L) (by linarith : 1 ≤ L) (by linarith : 1 ≤ 4 * L) hsm (by nlinarith)).1
    have hfar_int : IntegrableOn (Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U (4 * L))
        (Metric.ball (0 : Ed d) L) volume := by
      have hmeas : Measurable (Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) (B.z n) U (4 * L)) := by
        unfold Ffar
        have hmsum : Measurable (fun u : Ed d =>
            ∑ i ∈ farIdx d (B.N n) (B.x n) (B.z n) (4 * L),
              ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) :=
          Finset.measurable_sum _ fun i _ =>
            ((stereo_contDiff (B.z n) U h).continuous.sub continuous_const).norm.measurable.pow_const (-s)
        exact measurable_const.mul (hmsum.sub measurable_const)
      refine (integrableOn_const (C := Cfb * ((4 * L) ^ d * (1 + 2 * (4 * L)) ^ ((d : ℝ) - s) +
          (4 * L) ^ ((d : ℝ) - s - 1) * L)) (hs := measure_ball_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
      rw [Real.norm_eq_abs]
      exact hfar (B.N n) (B.hN n) (B.x n) (B.hmin n) (B.z n) U hU hL le_rfl hsm u
        (Metric.ball_subset_closedBall hu)
    exact (hnr.add hfar_int).congr (ae_of_all _ fun u =>
      (Fpot_stereo_eq_near_add_far s (by have := B.hN n; omega) (B.x n) (B.z n) U hU (4 * L) u).symm)
  have hFn_nn : ∀ᵐ u ∂(volume.restrict E), 0 ≤ Fn u := by
    refine ae_restrict_of_ae ?_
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
    rw [ae_iff]
    refine le_antisymm ((measure_mono fun u hu => ?_).trans hbad.le) bot_le
    by_contra hne
    exact hu (Fpot_nonneg (by omega) (by have := B.hN n; omega) (B.hmin n) (fun j h => hne ⟨j, h⟩))
  have hFn_E_nn : 0 ≤ ∫ u in E, Fn u := integral_nonneg_of_ae hFn_nn
  have hdiff_le : (∫ u in E, Fn u) - (∫ u in E, F_lim hd hs_gt hsd B hL u) ≤ ε := by
    rw [← integral_sub (hFn_int.mono_set hE_sub) (hint_L.mono_set hE_sub)]
    calc ∫ u in E, (Fn u - F_lim hd hs_gt hsd B hL u)
        ≤ ∫ u in E, |Fn u - F_lim hd hs_gt hsd B hL u| :=
          setIntegral_mono_on ((hFn_int.mono_set hE_sub).sub (hint_L.mono_set hE_sub))
            ((hFn_int.mono_set hE_sub).sub (hint_L.mono_set hE_sub)).abs hE_meas (fun _ _ => le_abs_self _)
      _ ≤ ∫ u in Metric.ball (0 : Ed d) L, |Fn u - F_lim hd hs_gt hsd B hL u| :=
          setIntegral_mono_set (hFn_int.sub hint_L).abs (ae_of_all _ fun _ => abs_nonneg _)
            (Eventually.of_forall hE_sub)
      _ ≤ ε := hn.le
  dsimp [ε] at hdiff_le
  linarith

/-- Ball-average convergence of `F_lim B L` at any point `y ∈ ball 0 L` with `FnearLimENN B L y ≠ ⊤` (§3). -/
lemma F_lim_ball_avg_tendsto {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {L : ℝ} (hL : 4 ≤ L) {y : Ed d} (hy : y ∈ Metric.ball (0 : Ed d) L)
    (hfin : FnearLimENN hd B L y ≠ ⊤) :
    Tendsto (fun ε : ℝ => (volume (Metric.ball y ε)).toReal⁻¹ *
      ∫ u in Metric.ball y ε, F_lim hd hs_gt hsd B hL u)
      (nhdsWithin 0 (Ioi 0)) (nhds (F_lim hd hs_gt hsd B hL y)) := by
  have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
  have : SigmaFinite (blowupMeasure hd B) := inferInstance
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let μ := blowupMeasure hd B
  let χ : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
  have hy_norm : ‖y‖ < L := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hχ_y : χ y = 1 := radBump_eq_one (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)
    (by rw [sub_zero]; linarith)
  -- μ {y} = 0 because otherwise FnearLimENN B L y = ⊤
  have hμ_sing : μ {y} = 0 := by
    by_contra hne
    apply hfin
    have hge : ENNReal.ofReal (χ y) * (ENNReal.ofReal ‖y - y‖) ^ (-s) * μ {y} ≤
        FnearLimENN hd B L y := by
      calc ENNReal.ofReal (χ y) * (ENNReal.ofReal ‖y - y‖) ^ (-s) * μ {y}
          = ∫⁻ w in ({y} : Set (Ed d)), ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖y - w‖) ^ (-s) ∂μ := by
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
        _ ≤ FnearLimENN hd B L y := setLIntegral_le_lintegral _ _
    rw [hχ_y, ENNReal.ofReal_one, one_mul, sub_self, norm_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (by linarith), ENNReal.top_mul hne] at hge
    exact top_le_iff.mp hge
  have hae_ne : ∀ᵐ w ∂μ, w ≠ y := by
    rw [ae_iff, show {w : Ed d | ¬ w ≠ y} = {y} by ext w; simp]
    exact hμ_sing
  -- Integrability of w ↦ χ w * ‖y - w‖^(-s) with respect to μ
  have hint_y : Integrable (fun w : Ed d => χ w * ‖y - w‖ ^ (-s)) μ := by
    have hmeas : Measurable (fun w : Ed d => χ w * ‖y - w‖ ^ (-s)) :=
      (continuous_radBump _ _ _).measurable.mul
        ((continuous_const.sub continuous_id).norm.measurable.pow_const (-s))
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hcongr : ∫⁻ w : Ed d, ‖χ w * ‖y - w‖ ^ (-s)‖ₑ ∂μ = FnearLimENN hd B L y := by
      unfold FnearLimENN
      refine lintegral_congr_ae (hae_ne.mono fun w hw => ?_)
      have hpos : 0 < ‖y - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
      dsimp only [χ]
      rw [Real.eNorm_eq_ofReal (mul_nonneg (radBump_nonneg _ _ _ _) (Real.rpow_nonneg hpos.le _)),
        ENNReal.ofReal_mul (radBump_nonneg _ _ _ _), ENNReal.ofReal_rpow_of_pos hpos]
    rw [hcongr]
    exact hfin.lt_top
  have hFnear_eq_int : (FnearLimENN hd B L y).toReal = ∫ w : Ed d, χ w * ‖y - w‖ ^ (-s) ∂μ := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun w =>
      mul_nonneg (radBump_nonneg _ _ _ _) (Real.rpow_nonneg (norm_nonneg _) _))
    have h2 : ∫⁻ w : Ed d, ENNReal.ofReal (χ w * ‖y - w‖ ^ (-s)) ∂μ = FnearLimENN hd B L y := by
      unfold FnearLimENN
      refine lintegral_congr_ae (hae_ne.mono fun w hw => ?_)
      have hpos : 0 < ‖y - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
      dsimp only [χ]
      rw [ENNReal.ofReal_mul (radBump_nonneg _ _ _ _), ENNReal.ofReal_rpow_of_pos hpos]
    rw [h2] at h1
    rw [← h1, ENNReal.toReal_ofReal (integral_nonneg fun w =>
      mul_nonneg (radBump_nonneg _ _ _ _) (Real.rpow_nonneg (norm_nonneg _) _))]
  -- Split F_lim = FnearLim + FfarLim on ball y ε for ε < L - ‖y‖
  obtain ⟨_, hfar_cont, _⟩ := FfarLim_lip_and_uniform hd hs_gt hsd B hL
  obtain ⟨_, hint_near_L, _, _, _⟩ := FnearLim_integrable_and_trunc_le hd hs0 hsd B hL
  have hfar_int_L : IntegrableOn (FfarLim hd hs_gt hsd B hL) (Metric.ball (0 : Ed d) L) volume :=
    (hfar_cont.integrableOn_compact (isCompact_closedBall (0 : Ed d) L)).mono_set
      Metric.ball_subset_closedBall
  have hfar_avg : Tendsto (fun ε : ℝ => (volume (Metric.ball y ε)).toReal⁻¹ *
      ∫ u in Metric.ball y ε, FfarLim hd hs_gt hsd B hL u)
      (nhdsWithin 0 (Ioi 0)) (nhds (FfarLim hd hs_gt hsd B hL y)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    have hcont_at : ContinuousAt (FfarLim hd hs_gt hsd B hL) y :=
      hfar_cont.continuousAt (Metric.closedBall_mem_nhds_of_mem hy)
    obtain ⟨δ₁, hδ₁, hcont_δ⟩ := Metric.continuousAt_iff.mp hcont_at (η / 2) (by positivity)
    let δ := min δ₁ (L - ‖y‖)
    have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr hy_norm)
    refine ⟨δ, hδ, fun ε hε_pos hε_dist => ?_⟩
    have hε0 : 0 < ε := hε_pos
    have hε_lt : ε < δ := by simpa [Real.dist_eq, abs_of_pos hε0] using hε_dist
    have hsub : Metric.ball y ε ⊆ Metric.ball (0 : Ed d) L := fun u hu => by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
      have htri : ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by have := norm_add_le (u - y) y; simpa using this
      have : ε < L - ‖y‖ := lt_of_lt_of_le hε_lt (min_le_right _ _)
      linarith
    have hvol_pos : 0 < (volume (Metric.ball y ε)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume y hε0).ne' measure_ball_lt_top.ne
    have hsub_eq : (volume (Metric.ball y ε)).toReal⁻¹ *
          (∫ u in Metric.ball y ε, FfarLim hd hs_gt hsd B hL u) -
        FfarLim hd hs_gt hsd B hL y =
        (volume (Metric.ball y ε)).toReal⁻¹ *
          ∫ u in Metric.ball y ε, (FfarLim hd hs_gt hsd B hL u - FfarLim hd hs_gt hsd B hL y) := by
      rw [integral_sub (hfar_int_L.mono_set hsub) (integrableOn_const (hs := measure_ball_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Measure.real_def, mul_sub]
      congr 1; field_simp [hvol_pos.ne']
    rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
    have hbd : |∫ u in Metric.ball y ε, (FfarLim hd hs_gt hsd B hL u - FfarLim hd hs_gt hsd B hL y)| ≤
        (volume (Metric.ball y ε)).toReal * (η / 2) := by
      calc |∫ u in Metric.ball y ε, (FfarLim hd hs_gt hsd B hL u - FfarLim hd hs_gt hsd B hL y)|
          ≤ ∫ u in Metric.ball y ε, |FfarLim hd hs_gt hsd B hL u - FfarLim hd hs_gt hsd B hL y| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _u in Metric.ball y ε, (η / 2) := by
            refine setIntegral_mono_on
              ((hfar_int_L.mono_set hsub).sub (integrableOn_const (hs := measure_ball_lt_top.ne))).abs
              (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun u hu => ?_
            have hud : dist u y < δ₁ := lt_trans (Metric.mem_ball.mp hu)
              (lt_of_lt_of_le hε_lt (min_le_left _ _))
            exact (Real.dist_eq _ _ ▸ hcont_δ hud).le
        _ = (volume (Metric.ball y ε)).toReal * (η / 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    calc (volume (Metric.ball y ε)).toReal⁻¹ *
          |∫ u in Metric.ball y ε, (FfarLim hd hs_gt hsd B hL u - FfarLim hd hs_gt hsd B hL y)|
        ≤ (volume (Metric.ball y ε)).toReal⁻¹ * ((volume (Metric.ball y ε)).toReal * (η / 2)) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hvol_pos.le)
      _ = η / 2 := by field_simp [hvol_pos.ne']
      _ < η := by linarith
  -- Near-field ball average convergence by Tonelli + ball_avg_riesz_le + dominated convergence
  obtain ⟨Cavg, hCavg_pos, havg_le⟩ := ball_avg_riesz_le hd hs0 hsd
  have hnear_avg : Tendsto (fun ε : ℝ => (volume (Metric.ball y ε)).toReal⁻¹ *
      ∫ u in Metric.ball y ε, (FnearLimENN hd B L u).toReal)
      (nhdsWithin 0 (Ioi 0)) (nhds ((FnearLimENN hd B L y).toReal)) := by
    let G_avg : ℝ → Ed d → ℝ := fun ε w =>
      χ w * ((volume (Metric.ball y ε)).toReal⁻¹ * ∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s))
    -- For 0 < ε < L - ‖y‖, Tonelli gives (vol B_ε)⁻¹ ∫_{B_ε} FnearLim = ∫ w, G_avg ε w ∂μ
    have hton_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        (volume (Metric.ball y ε)).toReal⁻¹ * ∫ u in Metric.ball y ε, (FnearLimENN hd B L u).toReal =
          ∫ w : Ed d, G_avg ε w ∂μ := by
      have hmem : Set.Ioo (0 : ℝ) (L - ‖y‖) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
        Ioo_mem_nhdsGT (sub_pos.mpr hy_norm)
      filter_upwards [hmem] with ε ⟨hε0, hε_lt⟩
      have hsub : Metric.ball y ε ⊆ Metric.ball (0 : Ed d) L := fun u hu => by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
        have htri : ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by have := norm_add_le (u - y) y; simpa using this
        linarith
      have hvol_pos : 0 < (volume (Metric.ball y ε)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume y hε0).ne' measure_ball_lt_top.ne
      have hmeas_kern : Measurable (fun p : Ed d × Ed d =>
          ENNReal.ofReal (χ p.2) * (ENNReal.ofReal ‖p.1 - p.2‖) ^ (-s)) :=
        (ENNReal.measurable_ofReal.comp ((continuous_radBump _ _ _).measurable.comp measurable_snd)).mul
          ((ENNReal.measurable_ofReal.comp (continuous_fst.sub continuous_snd).norm.measurable).pow_const (-s))
      -- Compare ENNReal double lintegrals and convert to real
      have hae_fin_L := (FnearLim_integrable_and_trunc_le hd hs0 hsd B hL).1
      have hae_fin_ε : ∀ᵐ u ∂(volume.restrict (Metric.ball y ε)), FnearLimENN hd B L u ≠ ⊤ :=
        ae_restrict_of_ae_restrict_of_subset hsub hae_fin_L
      have hLHS_enn : ENNReal.ofReal (∫ u in Metric.ball y ε, (FnearLimENN hd B L u).toReal) =
          ∫⁻ u in Metric.ball y ε, FnearLimENN hd B L u ∂volume := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint_near_L.mono_set hsub)
          (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
        exact lintegral_congr_ae (hae_fin_ε.mono fun u hu => ENNReal.ofReal_toReal hu)
      have hG_int : Integrable (G_avg ε) μ := by
        have hmeas_G : Measurable (G_avg ε) := by
          refine (continuous_radBump _ _ _).measurable.mul (measurable_const.mul ?_)
          have hjm : Measurable (fun p : Ed d × Ed d => ‖p.1 - p.2‖ ^ (-s)) :=
            (continuous_fst.sub continuous_snd).norm.measurable.pow_const (-s)
          exact hjm.stronglyMeasurable.integral_prod_left'.measurable
        refine (hint_y.const_mul Cavg).mono' hmeas_G.aestronglyMeasurable (hae_ne.mono fun w hw => ?_)
        have hnn : 0 ≤ G_avg ε w := mul_nonneg (radBump_nonneg _ _ _ _)
          (mul_nonneg (inv_nonneg.mpr hvol_pos.le)
            (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
        rw [Real.norm_of_nonneg hnn]
        calc G_avg ε w
            ≤ χ w * (Cavg * ‖y - w‖ ^ (-s)) :=
              mul_le_mul_of_nonneg_left (havg_le y w hw hε0).2 (radBump_nonneg _ _ _ _)
          _ = Cavg * (χ w * ‖y - w‖ ^ (-s)) := by ring
      have hRHS_enn : ENNReal.ofReal (∫ w : Ed d, G_avg ε w ∂μ) =
          ENNReal.ofReal ((volume (Metric.ball y ε)).toReal⁻¹) *
            ∫⁻ w : Ed d, ∫⁻ u in Metric.ball y ε,
              ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun w =>
          mul_nonneg (radBump_nonneg _ _ _ _) (mul_nonneg (inv_nonneg.mpr hvol_pos.le)
            (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)))]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae (hae_ne.mono fun w hw => ?_)
        have hbu_ne : ∀ᵐ u ∂(volume.restrict (Metric.ball y ε)), u ≠ w := by
          refine ae_restrict_of_ae ?_
          rw [ae_iff, show {u : Ed d | ¬ u ≠ w} = {w} by ext u; simp]
          exact Part3aFracOp.volume_singleton_ed (d := d) (by omega) w
        have hint_u := (havg_le y w hw hε0).1
        have hu_enn : ENNReal.ofReal (∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s)) =
            ∫⁻ u in Metric.ball y ε, (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂volume := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_u
            (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
          exact lintegral_congr_ae (hbu_ne.mono fun u hu =>
            (ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu))).symm)
        have hmeas_u : Measurable (fun u : Ed d => (ENNReal.ofReal ‖u - w‖) ^ (-s)) :=
          (ENNReal.measurable_ofReal.comp (continuous_id.sub continuous_const).norm.measurable).pow_const (-s)
        dsimp [G_avg]
        rw [ENNReal.ofReal_mul (radBump_nonneg _ _ _ _), ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le),
          hu_enn, lintegral_const_mul _ hmeas_u]
        ring
      have hswap := MeasureTheory.lintegral_lintegral_swap
        (μ := volume.restrict (Metric.ball y ε)) (ν := μ)
        (f := fun u w => ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖u - w‖) ^ (-s)) hmeas_kern.aemeasurable
      have heq_enn : ENNReal.ofReal ((volume (Metric.ball y ε)).toReal⁻¹ *
            ∫ u in Metric.ball y ε, (FnearLimENN hd B L u).toReal) =
          ENNReal.ofReal (∫ w : Ed d, G_avg ε w ∂μ) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le), hLHS_enn, hRHS_enn, ← hswap]
        rfl
      exact (ENNReal.ofReal_eq_ofReal_iff
        (mul_nonneg (inv_nonneg.mpr hvol_pos.le)
          (setIntegral_nonneg measurableSet_ball fun _ _ => ENNReal.toReal_nonneg))
        (integral_nonneg fun w => mul_nonneg (radBump_nonneg _ _ _ _)
          (mul_nonneg (inv_nonneg.mpr hvol_pos.le)
            (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)))).mp heq_enn
    rw [hFnear_eq_int]
    refine (tendsto_integral_filter_of_dominated_convergence (fun w => Cavg * (χ w * ‖y - w‖ ^ (-s)))
      ?_ ?_ (hint_y.const_mul Cavg) ?_).congr' (hton_eq.mono fun _ h => h.symm)
    · refine Eventually.of_forall fun ε => ?_
      have hmeas_G : Measurable (G_avg ε) :=
        (continuous_radBump _ _ _).measurable.mul (measurable_const.mul
          (((continuous_fst.sub continuous_snd).norm.measurable.pow_const (-s)).stronglyMeasurable.integral_prod_left'.measurable))
      exact hmeas_G.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
      filter_upwards [hae_ne] with w hw
      have hvol_pos : 0 < (volume (Metric.ball y ε)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume y hε0).ne' measure_ball_lt_top.ne
      have hnn : 0 ≤ G_avg ε w := mul_nonneg (radBump_nonneg _ _ _ _)
        (mul_nonneg (inv_nonneg.mpr hvol_pos.le)
          (setIntegral_nonneg measurableSet_ball fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
      rw [Real.norm_of_nonneg hnn]
      calc G_avg ε w ≤ χ w * (Cavg * ‖y - w‖ ^ (-s)) :=
            mul_le_mul_of_nonneg_left (havg_le y w hw hε0).2 (radBump_nonneg _ _ _ _)
        _ = Cavg * (χ w * ‖y - w‖ ^ (-s)) := by ring
    · filter_upwards [hae_ne] with w hw
      refine Tendsto.const_mul (χ w) ?_
      -- Continuity of u ↦ ‖u - w‖^(-s) at y ≠ w gives ball average → ‖y - w‖^(-s)
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      have hdw_pos : 0 < ‖y - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
      have hcont_at : ContinuousAt (fun u : Ed d => ‖u - w‖ ^ (-s)) y :=
        ContinuousAt.rpow_const (continuous_id.sub continuous_const).norm.continuousAt
          (Or.inl hdw_pos.ne')
      obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousAt_iff.mp hcont_at (η / 2) (by positivity)
      refine ⟨δ, hδ, fun ε hε_pos hε_dist => ?_⟩
      have hε0 : 0 < ε := hε_pos
      have hε_lt : ε < δ := by simpa [Real.dist_eq, abs_of_pos hε0] using hε_dist
      have hvol_pos : 0 < (volume (Metric.ball y ε)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume y hε0).ne' measure_ball_lt_top.ne
      have hint_u := (havg_le y w hw hε0).1
      have hsub_eq : (volume (Metric.ball y ε)).toReal⁻¹ * (∫ u in Metric.ball y ε, ‖u - w‖ ^ (-s)) -
            ‖y - w‖ ^ (-s) =
          (volume (Metric.ball y ε)).toReal⁻¹ * ∫ u in Metric.ball y ε, (‖u - w‖ ^ (-s) - ‖y - w‖ ^ (-s)) := by
        rw [integral_sub hint_u (integrableOn_const (hs := measure_ball_lt_top.ne)),
          setIntegral_const, smul_eq_mul, Measure.real_def, mul_sub]
        congr 1; field_simp [hvol_pos.ne']
      rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
      have hbd : |∫ u in Metric.ball y ε, (‖u - w‖ ^ (-s) - ‖y - w‖ ^ (-s))| ≤
          (volume (Metric.ball y ε)).toReal * (η / 2) := by
        calc |∫ u in Metric.ball y ε, (‖u - w‖ ^ (-s) - ‖y - w‖ ^ (-s))|
            ≤ ∫ u in Metric.ball y ε, |‖u - w‖ ^ (-s) - ‖y - w‖ ^ (-s)| := abs_integral_le_integral_abs
          _ ≤ ∫ _u in Metric.ball y ε, (η / 2) :=
              setIntegral_mono_on (hint_u.sub (integrableOn_const (hs := measure_ball_lt_top.ne))).abs
                (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
                (fun u hu => (Real.dist_eq _ _ ▸ hcont_δ (lt_trans (Metric.mem_ball.mp hu) hε_lt)).le)
          _ = (volume (Metric.ball y ε)).toReal * (η / 2) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      calc (volume (Metric.ball y ε)).toReal⁻¹ *
            |∫ u in Metric.ball y ε, (‖u - w‖ ^ (-s) - ‖y - w‖ ^ (-s))|
          ≤ (volume (Metric.ball y ε)).toReal⁻¹ * ((volume (Metric.ball y ε)).toReal * (η / 2)) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hvol_pos.le)
        _ = η / 2 := by field_simp [hvol_pos.ne']
        _ < η := by linarith
  -- Add near and far ball averages
  have hev_add : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      (volume (Metric.ball y ε)).toReal⁻¹ * ∫ u in Metric.ball y ε, F_lim hd hs_gt hsd B hL u =
      (volume (Metric.ball y ε)).toReal⁻¹ * (∫ u in Metric.ball y ε, (FnearLimENN hd B L u).toReal) +
      (volume (Metric.ball y ε)).toReal⁻¹ * (∫ u in Metric.ball y ε, FfarLim hd hs_gt hsd B hL u) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy_norm)] with ε ⟨_, hε_lt⟩
    have hsub : Metric.ball y ε ⊆ Metric.ball (0 : Ed d) L := fun u hu => by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
      have htri : ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by have := norm_add_le (u - y) y; simpa using this
      linarith
    unfold F_lim
    rw [integral_add (hint_near_L.mono_set hsub) (hfar_int_L.mono_set hsub), mul_add]
  exact (hnear_avg.add hfar_avg).congr' (hev_add.mono fun _ h => h.symm)

/-- Support contact (§3): at every `y ∈ measSupp (blowupMeasure hd B)`, `FnearLimENN B L y ≠ ⊤`
and `F_lim B L y = 0` for every window `L` containing `y` in `ball 0 L`. -/
theorem F_lim_support_contact {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {L : ℝ} (hL : 4 ≤ L) {y : Ed d} (hy_ball : y ∈ Metric.ball (0 : Ed d) L)
    (hy_supp : y ∈ measSupp (blowupMeasure hd B)) :
    FnearLimENN hd B L y ≠ ⊤ ∧ F_lim hd hs_gt hsd B hL y = 0 := by
  have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let μ := blowupMeasure hd B
  let χ : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
  have hy_norm : ‖y‖ < L := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
  obtain ⟨_, hfar_cont, hfar_unif⟩ := FfarLim_lip_and_uniform hd hs_gt hsd B hL
  -- Step 1: For every H > 0, (∫ w, χ w * rieszTrunc H s ‖y - w‖ ∂μ) + FfarLim B L y ≤ 0
  have hle_zero_H : ∀ H : ℝ, 0 < H →
      (∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖y - w‖ ∂μ) +
        FfarLim hd hs_gt hsd B hL y ≤ 0 := by
    intro H hH
    let Ftr_lim : Ed d → ℝ := fun u =>
      ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ∂μ
    have hFtr_cont : Continuous Ftr_lim := by
      obtain ⟨Cμ, _, hμ_ball⟩ := blowupMeasure_closedBall_le hd B
      have hμ5 := hμ_ball (0 : Ed d) (by linarith : 1 ≤ 5 * L)
      have hct_tr_w : ∀ u : Ed d, Continuous (fun w : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) := fun u => by
        have heq : (fun w : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) =
            (fun r : ℝ => Part3aRieszInv.rieszTrunc H s |r|) ∘ (fun w : Ed d => ‖u - w‖) := by
          ext w; simp [abs_of_nonneg (norm_nonneg _)]
        rw [heq]
        exact (Part3aRieszInv.continuous_rieszTrunc hH hs0).comp (continuous_const.sub continuous_id).norm
      have hct_tr_u : ∀ w : Ed d, Continuous (fun u : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) := fun w => by
        have heq : (fun u : Ed d => Part3aRieszInv.rieszTrunc H s ‖u - w‖) =
            (fun r : ℝ => Part3aRieszInv.rieszTrunc H s |r|) ∘ (fun u : Ed d => ‖u - w‖) := by
          ext u; simp [abs_of_nonneg (norm_nonneg _)]
        rw [heq]
        exact (Part3aRieszInv.continuous_rieszTrunc hH hs0).comp (continuous_id.sub continuous_const).norm
      refine continuous_of_dominated
        (bound := fun w : Ed d => (Metric.closedBall (0 : Ed d) (5 * L)).indicator (fun _ => H) w)
        (fun u => ((continuous_radBump _ _ _).mul (hct_tr_w u)).aestronglyMeasurable)
        (fun u => ae_of_all _ fun w => ?_)
        ((integrableOn_const (hs := (lt_of_le_of_lt hμ5 ENNReal.ofReal_lt_top).ne)).integrable_indicator
          measurableSet_closedBall)
        (ae_of_all _ fun w => continuous_const.mul (hct_tr_u w))
      have htr_nn : 0 ≤ Part3aRieszInv.rieszTrunc H s ‖u - w‖ := by
        unfold Part3aRieszInv.rieszTrunc; split_ifs; exact hH.le; exact le_min hH.le (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_of_nonneg (mul_nonneg (radBump_nonneg _ _ _ _) htr_nn)]
      by_cases hw : w ∈ Metric.closedBall (0 : Ed d) (5 * L)
      · rw [Set.indicator_of_mem hw]
        have hleH : Part3aRieszInv.rieszTrunc H s ‖u - w‖ ≤ H := by
          unfold Part3aRieszInv.rieszTrunc; split_ifs; exact le_rfl; exact min_le_left _ _
        calc χ w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ≤ 1 * H :=
              mul_le_mul (radBump_le_one _ _ _ _) hleH htr_nn zero_le_one
          _ = H := one_mul _
      · rw [Set.indicator_of_notMem hw]
        have hgt : 5 * L < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
        change radBump (0 : Ed d) (4 * L) (5 * L) w * Part3aRieszInv.rieszTrunc H s ‖u - w‖ ≤ 0
        rw [radBump_eq_zero (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith) (by rw [sub_zero]; exact hgt.le),
          zero_mul]
    -- Show Ftr_lim y + FfarLim y ≤ ε for every ε > 0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hcont_sum : ContinuousAt (fun u : Ed d => Ftr_lim u + FfarLim hd hs_gt hsd B hL u) y :=
      hFtr_cont.continuousAt.add (hfar_cont.continuousAt (Metric.closedBall_mem_nhds_of_mem hy_ball))
    obtain ⟨δ₁, hδ₁, hcont_δ⟩ := Metric.continuousAt_iff.mp hcont_sum (ε / 4) (by positivity)
    let δ := min δ₁ (L - ‖y‖)
    have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr hy_norm)
    -- Since y ∈ measSupp μ, μ (ball y (δ / 2)) > 0, so blowupEmpSum of radBumpCc y (δ/2) δ > 0 eventually
    have hμ_pos : 0 < μ (Metric.ball y (δ / 2)) := hy_supp (δ / 2) (by positivity)
    let fδ : C_c(Ed d, ℝ) := radBumpCc y (r₁ := δ / 2) (r₂ := δ) (by linarith)
    have hfδ_int_pos : 0 < ∫ w : Ed d, fδ w ∂μ := by
      have hsub_le : (Metric.ball y (δ / 2)).indicator (fun _ => (1 : ℝ)) ≤ fδ := fun w => by
        by_cases hw : w ∈ Metric.ball y (δ / 2)
        · rw [Set.indicator_of_mem hw]
          have hw_le : ‖w - y‖ ≤ δ / 2 := by
            have h1 := Metric.mem_ball.mp hw; rw [dist_eq_norm] at h1; exact h1.le
          exact (radBump_eq_one y (r₁ := δ / 2) (r₂ := δ) (by linarith) hw_le).ge
        · rw [Set.indicator_of_notMem hw]; exact radBump_nonneg _ _ _ _
      have hball_lt : μ (Metric.ball y (δ / 2)) < ⊤ :=
        lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) (isCompact_closedBall y (δ / 2)).measure_lt_top
      have h1 : (μ (Metric.ball y (δ / 2))).toReal ≤ ∫ w : Ed d, fδ w ∂μ := by
        calc (μ (Metric.ball y (δ / 2))).toReal
            = ∫ w : Ed d, (Metric.ball y (δ / 2)).indicator (fun _ => (1 : ℝ)) w ∂μ := by
              rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
          _ ≤ ∫ w : Ed d, fδ w ∂μ := integral_mono
              ((integrableOn_const (hs := hball_lt.ne)).integrable_indicator measurableSet_ball)
              (fδ.continuous.integrable_of_hasCompactSupport fδ.hasCompactSupport) hsub_le
      exact lt_of_lt_of_le (ENNReal.toReal_pos hμ_pos.ne' hball_lt.ne) h1
    have ht_fδ := tendsto_blowupEmpSum hd B fδ
    have hev_pt : ∀ᶠ n in (blowupUF : Filter ℕ), ∃ i : Fin (B.N n), ‖blowupPt B n i - y‖ < δ := by
      have hev_pos := (tendsto_order.mp ht_fδ).1 0 hfδ_int_pos
      exact hev_pos.mono fun n hn => by
        unfold blowupEmpSum at hn
        have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
          KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
        have hsum_pos : 0 < ∑ i : Fin (B.N n), fδ (blowupPt B n i) := by
          by_contra hle; push Not at hle
          have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hKpos.le) hle
          linarith
        have hex_pos : ∃ i : Fin (B.N n), 0 < fδ (blowupPt B n i) := by
          by_contra hall; push Not at hall
          have := Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i
          linarith
        obtain ⟨i, hi⟩ := hex_pos
        refine ⟨i, ?_⟩
        by_contra hge; push Not at hge
        have h0 : fδ (blowupPt B n i) = 0 := radBump_eq_zero y (r₁ := δ / 2) (r₂ := δ) (by linarith) hge
        linarith
    have hev_H : ∀ᶠ n in atTop, H / KAnom d (B.N n) (B.x n) ≤ ε / 4 := by
      have ht0 : Tendsto (fun n => H / KAnom d (B.N n) (B.x n)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop B.hK_top
      exact ((Metric.tendsto_nhds.mp ht0) (ε / 4) (by positivity)).mono fun n hn => by
        rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans hn.le
    have hev_all := hev_pt.and ((tendsto_FnearChi_trunc_uniform hd hs0 B hL hH (ε / 4) (by positivity)).and
      ((hfar_unif (ε / 4) (by positivity)).and (blowupUF_le_atTop hev_H)))
    obtain ⟨n, ⟨i, hi_dist⟩, htr_n, hfar_n, hHK⟩ := hev_all.exists
    set h := hAnom d (B.N n) (B.x n)
    have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
    have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
      KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
    let U := tangentFrame (B.z n)
    have hU := tangentFrame_ortho (B.z n)
    set wi := blowupPt B n i
    have hwi_ball : wi ∈ Metric.closedBall (0 : Ed d) L := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖wi‖ ≤ ‖wi - y‖ + ‖y‖ := by have := norm_add_le (wi - y) y; simpa using this
      have : δ ≤ L - ‖y‖ := min_le_right _ _
      linarith
    -- At wi = blowupPt B n i, Uscaled(x_i) ≤ 0 gives Ftr_n(wi) + FfarChi(wi) ≤ H / K_n
    have hself_le : (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ j : Fin (B.N n), χ (blowupPt B n j) *
            Part3aRieszInv.rieszTrunc H s (‖stereo (B.z n) U h wi - (B.x n j : Amb d)‖ / h) +
          FfarChi B n L wi ≤ H / KAnom d (B.N n) (B.x n) := by
      have hst_wi : stereo (B.z n) U h wi = (B.x n i : Amb d) :=
        stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
      have hstS_wi : stereoS (B.z n) U hU h wi = B.x n i := Subtype.ext hst_wi
      have hU_nonpos : Uscaled s (B.x n) (by have := B.hN n; omega) i (B.x n i) ≤ 0 :=
        Uscaled_self_nonpos (by omega) (by have := B.hN n; omega) (B.x n) i
      -- Compare truncated sum against full sum over j ≠ i plus self term ≤ H
      have hdiff_self : (KAnom d (B.N n) (B.x n))⁻¹ *
            ∑ j : Fin (B.N n), χ (blowupPt B n j) *
              Part3aRieszInv.rieszTrunc H s (‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ / h) -
            FnearChi B n L wi ≤ H / KAnom d (B.N n) (B.x n) := by
        unfold FnearChi
        rw [hst_wi, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have hrest_le : ∑ j ∈ Finset.univ.erase i,
            (χ (blowupPt B n j) *
              Part3aRieszInv.rieszTrunc H s (‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ / h) -
             χ (blowupPt B n j) * (h ^ s * ‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ ^ (-s))) ≤ 0 := by
          refine Finset.sum_nonpos fun j hj => ?_
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          have hdist_pos : 0 < ‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq => hne ((B.hmin n).1 (Subtype.ext heq)).symm))
          have hdiv_pos : 0 < ‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ / h := div_pos hdist_pos hh
          have hpow : (‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ / h) ^ (-s) =
              h ^ s * ‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ ^ (-s) := by
            rw [Real.div_rpow hdist_pos.le hh.le, Real.rpow_neg hh.le, div_inv_eq_mul, mul_comm]
          have hle : Part3aRieszInv.rieszTrunc H s (‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ / h) ≤
              h ^ s * ‖(B.x n i : Amb d) - (B.x n j : Amb d)‖ ^ (-s) := by
            unfold Part3aRieszInv.rieszTrunc
            simp only [not_le.mpr hdiv_pos, ↓reduceIte, hpow]
            exact min_le_right _ _
          have := mul_le_mul_of_nonneg_left hle (radBump_nonneg (0 : Ed d) (4 * L) (5 * L) (blowupPt B n j))
          linarith
        have hi_le : χ wi * Part3aRieszInv.rieszTrunc H s (‖(B.x n i : Amb d) - (B.x n i : Amb d)‖ / h) -
            χ wi * (h ^ s * ‖(B.x n i : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) ≤ H := by
          rw [sub_self, norm_zero, zero_div, Real.zero_rpow (by linarith), mul_zero, mul_zero, sub_zero]
          have htr0 : Part3aRieszInv.rieszTrunc H s 0 = H := by simp [Part3aRieszInv.rieszTrunc]
          rw [htr0]
          calc χ wi * H ≤ 1 * H := mul_le_mul_of_nonneg_right (radBump_le_one _ _ _ _) hH.le
            _ = H := one_mul _
        have htot := add_le_add hrest_le hi_le
        rw [zero_add] at htot
        calc (KAnom d (B.N n) (B.x n))⁻¹ * _ ≤ (KAnom d (B.N n) (B.x n))⁻¹ * H :=
              mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hKpos.le)
          _ = H / KAnom d (B.N n) (B.x n) := by ring
      have hFpot_wi : Fpot s (B.x n) (by have := B.hN n; omega) (stereoS (B.z n) U hU h wi) =
          Uscaled s (B.x n) (by have := B.hN n; omega) i (B.x n i) := by
        rw [hstS_wi, Fpot_eq_Uscaled_add s (by have := B.hN n; omega) (B.x n) i (B.x n i),
          sub_self, norm_zero, Real.zero_rpow (by linarith), mul_zero, zero_div, add_zero]
      have hdecomp_wi : FnearChi B n L wi + FfarChi B n L wi =
          Uscaled s (B.x n) (by have := B.hN n; omega) i (B.x n i) := by
        unfold FfarChi; linarith [hFpot_wi]
      rw [hst_wi]; linarith
    have h1 := (abs_le.mp (htr_n wi hwi_ball)).1
    have h2 := (abs_le.mp (hfar_n wi hwi_ball)).1
    have h3 : |Ftr_lim wi + FfarLim hd hs_gt hsd B hL wi -
        (Ftr_lim y + FfarLim hd hs_gt hsd B hL y)| < ε / 4 := by
      have hdist_wi : dist wi y < δ₁ :=
        lt_of_lt_of_le (by rw [dist_eq_norm]; exact hi_dist) (min_le_left _ _)
      simpa [Real.dist_eq] using hcont_δ hdist_wi
    have h4 := (abs_le.mp h3.le).1
    dsimp only [Ftr_lim, χ, μ] at h4
    dsimp only [χ, U, μ] at hself_le ⊢
    linarith
  -- Step 2: Take H = k + 1 ↑ ∞ via Monotone Convergence to get FnearLimENN B L y ≠ ⊤ and F_lim B L y ≤ 0
  have hmono : Monotone (fun k : ℕ => fun w : Ed d =>
      ENNReal.ofReal (χ w) * ENNReal.ofReal (Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖)) := by
    intro a b hab w
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    unfold Part3aRieszInv.rieszTrunc
    split_ifs
    · exact_mod_cast Nat.add_le_add_right hab 1
    · exact min_le_min (by exact_mod_cast Nat.add_le_add_right hab 1) le_rfl
  have hsup : ∀ w : Ed d, ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖y - w‖) ^ (-s) =
      ⨆ k : ℕ, ENNReal.ofReal (χ w) * ENNReal.ofReal (Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖) := by
    intro w
    rw [← ENNReal.mul_iSup]
    congr 1
    rcases eq_or_lt_of_le (norm_nonneg (y - w)) with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
      symm; rw [iSup_eq_top]; intro b hb
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hb.ne
      refine ⟨k, ?_⟩
      simp only [Part3aRieszInv.rieszTrunc, le_refl, ite_true]
      calc b < (k : ℝ≥0∞) := hk
        _ ≤ ENNReal.ofReal ((k : ℝ) + 1) := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast]; exact le_self_add
    · rw [ENNReal.ofReal_rpow_of_pos hpos]
      refine le_antisymm ?_ (iSup_le fun k => ENNReal.ofReal_le_ofReal (by
        unfold Part3aRieszInv.rieszTrunc; simp only [not_le.mpr hpos, ↓reduceIte]; exact min_le_right _ _))
      obtain ⟨k, hk⟩ := exists_nat_gt (‖y - w‖ ^ (-s))
      refine le_iSup_of_le k (ENNReal.ofReal_le_ofReal ?_)
      unfold Part3aRieszInv.rieszTrunc
      simp only [not_le.mpr hpos, ↓reduceIte]
      exact le_min (by linarith) le_rfl
  have hct_tr_k : ∀ k : ℕ, Continuous (fun w : Ed d => Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖) := fun k => by
    have heq : (fun w : Ed d => Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖) =
        (fun r : ℝ => Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s |r|) ∘ (fun w : Ed d => ‖y - w‖) := by
      ext w; simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact (Part3aRieszInv.continuous_rieszTrunc (by positivity : (0 : ℝ) < (k : ℝ) + 1) hs0).comp
      (continuous_const.sub continuous_id).norm
  have hm_k : ∀ k : ℕ, Measurable (fun w : Ed d =>
      ENNReal.ofReal (χ w) * ENNReal.ofReal (Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖)) := fun k =>
    (ENNReal.measurable_ofReal.comp (continuous_radBump _ _ _).measurable).mul
      (ENNReal.measurable_ofReal.comp (hct_tr_k k).measurable)
  have hFnear_le_enn : FnearLimENN hd B L y ≤ ENNReal.ofReal (-FfarLim hd hs_gt hsd B hL y) := by
    change ∫⁻ w : Ed d, ENNReal.ofReal (χ w) * (ENNReal.ofReal ‖y - w‖) ^ (-s) ∂μ ≤ _
    simp_rw [hsup]
    rw [lintegral_iSup hm_k hmono]
    refine iSup_le fun k => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hct : Continuous (fun w : Ed d => χ w * Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖) :=
      (continuous_radBump _ _ _).mul (hct_tr_k k)
    have hint_k : Integrable (fun w : Ed d => χ w * Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖) μ :=
      hct.integrable_of_hasCompactSupport
        ((hasCompactSupport_radBump (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)).mul_right)
    have hnn_k : ∀ w : Ed d, 0 ≤ χ w * Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖ := fun w => by
      refine mul_nonneg (radBump_nonneg _ _ _ _) ?_
      unfold Part3aRieszInv.rieszTrunc; split_ifs; exact hk_pos.le; exact le_min hk_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
    have h1 : ∫⁻ w : Ed d, ENNReal.ofReal (χ w) *
          ENNReal.ofReal (Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖) ∂μ =
        ENNReal.ofReal (∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc ((k : ℝ) + 1) s ‖y - w‖ ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ hnn_k)]
      exact lintegral_congr fun w => (ENNReal.ofReal_mul (radBump_nonneg _ _ _ _)).symm
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (by linarith [hle_zero_H ((k : ℝ) + 1) hk_pos])
  have hfin : FnearLimENN hd B L y ≠ ⊤ := (lt_of_le_of_lt hFnear_le_enn ENNReal.ofReal_lt_top).ne
  have hFlim_le0 : F_lim hd hs_gt hsd B hL y ≤ 0 := by
    unfold F_lim
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFnear_le_enn
    have hneg_nn : 0 ≤ -FfarLim hd hs_gt hsd B hL y := by
      have h0 : 0 ≤ ∫ w : Ed d, χ w * Part3aRieszInv.rieszTrunc 1 s ‖y - w‖ ∂μ :=
        integral_nonneg fun w => mul_nonneg (radBump_nonneg _ _ _ _) (by
          unfold Part3aRieszInv.rieszTrunc; split_ifs; norm_num; exact le_min zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
      linarith [hle_zero_H 1 zero_lt_one]
    rw [ENNReal.toReal_ofReal hneg_nn] at h1
    linarith
  -- Step 3: Ball-average convergence + nonnegativity of ball integrals gives F_lim B L y ≥ 0
  have havg := F_lim_ball_avg_tendsto hd hs_gt hsd B hL hy_ball hfin
  have hFlim_ge0 : 0 ≤ F_lim hd hs_gt hsd B hL y := by
    refine ge_of_tendsto havg ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy_norm)] with ε ⟨hε0, hε_lt⟩
    have hsub : Metric.ball y ε ⊆ Metric.ball (0 : Ed d) L := fun u hu => by
      simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
      have htri : ‖u‖ ≤ ‖u - y‖ + ‖y‖ := by have := norm_add_le (u - y) y; simpa using this
      linarith
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (F_lim_setIntegral_nonneg hd hs_gt hsd B hL measurableSet_ball hsub)
  exact ⟨hfin, le_antisymm hFlim_le0 hFlim_ge0⟩

/-- Helper Part A for `F_blowup_global_bound`: the recentered far-field sequence converges along `blowupUF`. -/
private lemma recentered_far_limit_tendsto {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    (x u : Ed d) {L : ℝ} (hL : 4 ≤ L) (hx_L : ‖x‖ + 8 ≤ L) (hu_cl : u ∈ Metric.closedBall x 3) :
    let χL : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
    let χx : Ed d → ℝ := radBump x 16 20
    let gu : Ed d → ℝ := fun w => (χL w - χx w) * ‖u - w‖ ^ (-s)
    let R_n : ℕ → ℝ := fun n =>
      FfarChi B n L u + (KAnom d (B.N n) (B.x n))⁻¹ *
        ∑ i : Fin (B.N n), (χL (blowupPt B n i) - χx (blowupPt B n i)) *
          ((hAnom d (B.N n) (B.x n)) ^ s *
            ‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u - (B.x n i : Amb d)‖ ^ (-s))
    Integrable gu (blowupMeasure hd B) ∧
    (∀ w : Ed d, χL w - χx w ≠ 0 → 13 ≤ ‖u - w‖) ∧
    Tendsto R_n (blowupUF : Filter ℕ)
      (nhds (FfarLim hd hs_gt hsd B hL u + ∫ w : Ed d, gu w ∂(blowupMeasure hd B))) := by
  intro χL χx gu R_n
  have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let μ := blowupMeasure hd B
  obtain ⟨Cp, hCp, hball_n⟩ := blowupPt_card_ball_le hd B
  have hu_x : ‖u - x‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_cl
  have hu_L : u ∈ Metric.closedBall (0 : Ed d) L := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖u‖ ≤ ‖u - x‖ + ‖x‖ := by have := norm_add_le (u - x) x; simpa using this
    linarith
  have hχx_le_L : ∀ w : Ed d, χx w ≤ χL w := fun w => by
    by_cases hw : ‖w - x‖ ≤ 20
    · have hw4L : ‖w‖ ≤ 4 * L := by
        have htri : ‖w‖ ≤ ‖w - x‖ + ‖x‖ := by have := norm_add_le (w - x) x; simpa using this
        linarith
      dsimp only [χx, χL]
      rw [radBump_eq_one (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith) (by rw [sub_zero]; exact hw4L)]
      exact radBump_le_one _ _ _ _
    · push Not at hw
      dsimp only [χx, χL]
      rw [radBump_eq_zero x (r₁ := 16) (r₂ := 20) (by norm_num) hw.le]
      exact radBump_nonneg _ _ _ _
  have hgu_dist : ∀ w : Ed d, χL w - χx w ≠ 0 → 13 ≤ ‖u - w‖ := fun w hw => by
    have hwx : 16 < ‖w - x‖ := by
      by_contra hle; push Not at hle
      have h1 : χx w = 1 := radBump_eq_one x (r₁ := 16) (r₂ := 20) (by norm_num) hle
      have h2 : χL w = 1 := by
        have htri : ‖w‖ ≤ ‖w - x‖ + ‖x‖ := by have := norm_add_le (w - x) x; simpa using this
        exact radBump_eq_one (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith) (by rw [sub_zero]; linarith)
      exact hw (by linarith)
    have htri : ‖w - x‖ ≤ ‖w - u‖ + ‖u - x‖ := by
      have := norm_add_le (w - u) (u - x); simpa using this
    rw [norm_sub_rev w u] at htri; linarith
  have hgu_cont : Continuous gu := by
    have heq : gu = fun w => (χL w - χx w) * (max ‖u - w‖ 13) ^ (-s) := by
      ext w
      by_cases hw : χL w - χx w = 0
      · simp [gu, hw]
      · simp [gu, max_eq_left (hgu_dist w hw)]
    rw [heq]
    exact ((continuous_radBump _ _ _).sub (continuous_radBump _ _ _)).mul
      (((continuous_const.sub continuous_id).norm.max continuous_const).rpow_const fun _ =>
        Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 13) (le_max_right _ _)).ne')
  have hgu_csupp : HasCompactSupport gu :=
    ((hasCompactSupport_radBump (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith)).sub
      (hasCompactSupport_radBump x (r₁ := 16) (r₂ := 20) (by norm_num))).mul_right
  let guCc : C_c(Ed d, ℝ) := ⟨⟨gu, hgu_cont⟩, hgu_csupp⟩
  refine ⟨hgu_cont.integrable_of_hasCompactSupport hgu_csupp, hgu_dist, ?_⟩
  have ht1 := tendsto_FfarChi_pt hd hs_gt hsd B hL hu_L
  have ht2 := tendsto_blowupEmpSum hd B guCc
  have hdiff0 : Tendsto (fun n =>
      (KAnom d (B.N n) (B.x n))⁻¹ *
        ∑ i : Fin (B.N n), (χL (blowupPt B n i) - χx (blowupPt B n i)) *
          ((hAnom d (B.N n) (B.x n)) ^ s *
            ‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u -
              (B.x n i : Amb d)‖ ^ (-s)) - blowupEmpSum B n guCc) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Bg : ℝ := Cp * (5 * L) ^ d * (13 : ℝ) ^ (-s) + 1
    have hbw_ev : ∀ᶠ n in atTop,
        ((1 + (hAnom d (B.N n) (B.x n)) ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * Bg < ε := by
      have ht : Tendsto (fun t : ℝ => ((1 + t ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * Bg)
          (nhds 0) (nhds 0) := by
        have hc : Continuous (fun t : ℝ => ((1 + t ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * Bg) :=
          (((continuous_const.add ((continuous_id.pow 2).mul continuous_const |>.div_const 4)).rpow_const
            fun t => Or.inl (by positivity : 1 + t ^ 2 * (5 * L) ^ 2 / 4 ≠ 0)).sub continuous_const).mul
            continuous_const
        simpa using hc.tendsto 0
      exact ((Metric.tendsto_nhds.mp (ht.comp B.hh_zero)) ε hε).mono fun n hn => by
        rw [Real.dist_eq, sub_zero] at hn; exact (le_abs_self _).trans_lt hn
    filter_upwards [hball_n 0 (by linarith : 1 ≤ 5 * L), hbw_ev] with n hcard_n hbw_n
    set h := hAnom d (B.N n) (B.x n)
    have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
    have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
      KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
    let U := tangentFrame (B.z n)
    have hU := tangentFrame_ortho (B.z n)
    rw [Real.dist_eq, sub_zero]
    unfold blowupEmpSum
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
    let S5 := Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - 0‖ ≤ 5 * L)
    have hsub : ∑ i : Fin (B.N n),
        ((χL (blowupPt B n i) - χx (blowupPt B n i)) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) - guCc (blowupPt B n i)) =
        ∑ i ∈ S5,
        ((χL (blowupPt B n i) - χx (blowupPt B n i)) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) - guCc (blowupPt B n i)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, not_le] at hi
      have hL0 : χL (blowupPt B n i) = 0 :=
        radBump_eq_zero (0 : Ed d) (by linarith) (by rw [sub_zero]; exact hi.le)
      have hx0 : χx (blowupPt B n i) = 0 :=
        le_antisymm ((hχx_le_L _).trans hL0.le) (radBump_nonneg _ _ _ _)
      change ((χL _ - χx _) * _ - gu _) = 0
      simp [gu, hL0, hx0]
    rw [hsub]
    have h1_le_base : 1 ≤ 1 + h ^ 2 * (5 * L) ^ 2 / 4 := by
      have hnn : 0 ≤ h ^ 2 * (5 * L) ^ 2 / 4 := by positivity
      linarith
    have hterm : ∀ i ∈ S5,
        |(χL (blowupPt B n i) - χx (blowupPt B n i)) *
          (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) - guCc (blowupPt B n i)| ≤
        ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * (13 : ℝ) ^ (-s) := by
      intro i hi
      simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero] at hi
      set wi := blowupPt B n i
      change |(χL wi - χx wi) * (h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s)) -
        (χL wi - χx wi) * ‖u - wi‖ ^ (-s)| ≤ _
      by_cases h0 : χL wi - χx wi = 0
      · rw [h0, zero_mul, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow h1_le_base hs0.le))
          (Real.rpow_nonneg (by norm_num) _)
      · have hd13 : 13 ≤ ‖u - wi‖ := hgu_dist wi h0
        have hch := stereo_chord_dist (B.z n) U hU hh u wi
        have hst_i : stereo (B.z n) U h wi = (B.x n i : Amb d) :=
          stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
        rw [hst_i] at hch
        have hst_eq : h ^ s * ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ ^ (-s) =
            (stereoWeight h u * stereoWeight h wi) ^ s * ‖u - wi‖ ^ (-s) := by
          have hd' : ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖ =
              h * ‖u - wi‖ / (stereoWeight h u * stereoWeight h wi) := by
            have h1 := (div_eq_iff hh.ne').mp hch; rw [h1]; ring
          rw [hd', Real.div_rpow (mul_nonneg hh.le (norm_nonneg _))
              (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le,
            Real.mul_rpow hh.le (norm_nonneg _),
            Real.rpow_neg (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le,
            div_inv_eq_mul]
          have hc : h ^ s * h ^ (-s) = 1 := by
            rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
          calc h ^ s * (h ^ (-s) * ‖u - wi‖ ^ (-s) * (stereoWeight h u * stereoWeight h wi) ^ s)
              = (h ^ s * h ^ (-s)) * ((stereoWeight h u * stereoWeight h wi) ^ s * ‖u - wi‖ ^ (-s)) := by ring
            _ = _ := by rw [hc, one_mul]
        rw [hst_eq]
        have hfac : (χL wi - χx wi) * ((stereoWeight h u * stereoWeight h wi) ^ s * ‖u - wi‖ ^ (-s)) -
            (χL wi - χx wi) * ‖u - wi‖ ^ (-s) =
            (χL wi - χx wi) * ((stereoWeight h u * stereoWeight h wi) ^ s - 1) * ‖u - wi‖ ^ (-s) := by ring
        rw [hfac]
        have hu_norm : ‖u‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_L
        have hu_sq : ‖u‖ ^ 2 ≤ (5 * L) ^ 2 := by nlinarith [norm_nonneg u]
        have hwi_sq : ‖wi‖ ^ 2 ≤ (5 * L) ^ 2 := by nlinarith [norm_nonneg wi]
        have hbw_u : stereoWeight h u ≤ Real.sqrt (1 + h ^ 2 * (5 * L) ^ 2 / 4) := by
          unfold stereoWeight; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
        have hbw_w : stereoWeight h wi ≤ Real.sqrt (1 + h ^ 2 * (5 * L) ^ 2 / 4) := by
          unfold stereoWeight; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
        have hprod_ge1 : 1 ≤ (stereoWeight h u * stereoWeight h wi) ^ s :=
          Real.one_le_rpow (by nlinarith [one_le_stereoWeight h u, one_le_stereoWeight h wi]) hs0.le
        have hprod_le : (stereoWeight h u * stereoWeight h wi) ^ s ≤
            (1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s := by
          have hmul : stereoWeight h u * stereoWeight h wi ≤ 1 + h ^ 2 * (5 * L) ^ 2 / 4 := by
            calc stereoWeight h u * stereoWeight h wi
                ≤ Real.sqrt (1 + h ^ 2 * (5 * L) ^ 2 / 4) * Real.sqrt (1 + h ^ 2 * (5 * L) ^ 2 / 4) :=
                  mul_le_mul hbw_u hbw_w (stereoWeight_pos h wi).le (Real.sqrt_nonneg _)
              _ = 1 + h ^ 2 * (5 * L) ^ 2 / 4 := Real.mul_self_sqrt (by positivity)
          exact Real.rpow_le_rpow (mul_pos (stereoWeight_pos h u) (stereoWeight_pos h wi)).le hmul hs0.le
        have hχ_le1 : χL wi - χx wi ≤ 1 := by
          linarith [radBump_le_one (0 : Ed d) (4 * L) (5 * L) wi, radBump_nonneg x 16 20 wi]
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hχx_le_L wi)) (sub_nonneg.mpr hprod_ge1))
          (Real.rpow_nonneg (norm_nonneg _) _))]
        calc (χL wi - χx wi) * ((stereoWeight h u * stereoWeight h wi) ^ s - 1) * ‖u - wi‖ ^ (-s)
            ≤ 1 * ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * (13 : ℝ) ^ (-s) :=
              mul_le_mul
                (mul_le_mul hχ_le1 (sub_le_sub_right hprod_le 1) (sub_nonneg.mpr hprod_ge1) zero_le_one)
                (Real.rpow_le_rpow_of_nonpos (by norm_num) hd13 (by linarith))
                (Real.rpow_nonneg (norm_nonneg _) _)
                (mul_nonneg zero_le_one (sub_nonneg.mpr (Real.one_le_rpow h1_le_base hs0.le)))
          _ = _ := by rw [one_mul]
    have hfac_nn : 0 ≤ ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * (13 : ℝ) ^ (-s) :=
      mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow h1_le_base hs0.le)) (Real.rpow_nonneg (by norm_num) _)
    have hcard_div : (S5.card : ℝ) / KAnom d (B.N n) (B.x n) ≤ Cp * (5 * L) ^ d := by
      rw [div_le_iff₀ hKpos]; linarith [hcard_n]
    calc (KAnom d (B.N n) (B.x n))⁻¹ * |∑ i ∈ S5, _|
        ≤ (KAnom d (B.N n) (B.x n))⁻¹ *
            ∑ _i ∈ S5, (((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * (13 : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm))
            (inv_nonneg.mpr hKpos.le)
      _ = ((S5.card : ℝ) / KAnom d (B.N n) (B.x n)) *
            (((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * (13 : ℝ) ^ (-s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Cp * (5 * L) ^ d) * (((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * (13 : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_right hcard_div hfac_nn
      _ ≤ ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * Bg := by
          have hnn : 0 ≤ (1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1 :=
            sub_nonneg.mpr (Real.one_le_rpow h1_le_base hs0.le)
          have hleB : Cp * (5 * L) ^ d * (13 : ℝ) ^ (-s) ≤ Bg := by dsimp [Bg]; linarith
          calc Cp * (5 * L) ^ d * (((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * (13 : ℝ) ^ (-s))
              = ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * (Cp * (5 * L) ^ d * (13 : ℝ) ^ (-s)) := by ring
            _ ≤ ((1 + h ^ 2 * (5 * L) ^ 2 / 4) ^ s - 1) * Bg := mul_le_mul_of_nonneg_left hleB hnn
      _ < ε := hbw_n
  have ht2' : Tendsto (fun n => (KAnom d (B.N n) (B.x n))⁻¹ *
      ∑ i : Fin (B.N n), (χL (blowupPt B n i) - χx (blowupPt B n i)) *
        ((hAnom d (B.N n) (B.x n)) ^ s *
          ‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u -
            (B.x n i : Amb d)‖ ^ (-s)))
      (blowupUF : Filter ℕ) (nhds (∫ w : Ed d, gu w ∂μ)) := by
    have hsum := (hdiff0.mono_left blowupUF_le_atTop).add ht2
    change Tendsto (fun n =>
        ((KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i : Fin (B.N n), (χL (blowupPt B n i) - χx (blowupPt B n i)) *
            ((hAnom d (B.N n) (B.x n)) ^ s *
              ‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u -
                (B.x n i : Amb d)‖ ^ (-s)) - blowupEmpSum B n guCc) + blowupEmpSum B n guCc)
        (blowupUF : Filter ℕ) (nhds (0 + ∫ w : Ed d, gu w ∂μ)) at hsum
    simpa only [zero_add, sub_add_cancel] using hsum
  exact ht1.add ht2'

/-- Helper for `recentered_far_limit_bound`: single-term bound on the recentered annulus `S20`. -/
private lemma recentered_annulus_term_le {d : ℕ} {s : ℝ} (hs0 : 0 < s) (B : BlowupSeq d s)
    (n : ℕ) (x u : Ed d) (hu_x : ‖u - x‖ ≤ 3)
    (hsm1 : hAnom d (B.N n) (B.x n) * (‖x‖ + 25) ≤ 1 / 4)
    (i : Fin (B.N n)) (hi : ‖blowupPt B n i - x‖ ≤ 20) :
    let h := hAnom d (B.N n) (B.x n)
    let U := tangentFrame (B.z n)
    let hU := tangentFrame_ortho (B.z n)
    let zx : S d := stereoS (B.z n) U hU h x
    let pu : S d := stereoS (B.z n) U hU h u
    let χx : Ed d → ℝ := radBump x 16 20
    |((if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) - χx (blowupPt B n i)) *
      (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s))| ≤ (8 : ℝ) ^ (-s) := by
  intro h U hU zx pu χx
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  by_cases hcoef : (if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) - χx (blowupPt B n i) = 0
  · rw [hcoef, zero_mul, abs_zero]; positivity
  · have hgt16 : 16 < ‖blowupPt B n i - x‖ := by
      by_contra hle; push Not at hle
      have h1 : χx (blowupPt B n i) = 1 := radBump_eq_one x (r₁ := 16) (r₂ := 20) (by norm_num) hle
      have h2 : i ∈ nearIdx d (B.N n) (B.x n) zx 16 := by
        simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        have hch := stereo_chord_dist (B.z n) U hU hh (blowupPt B n i) x
        have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
          stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
        rw [hst_i] at hch
        have hbw1 : 1 ≤ stereoWeight h (blowupPt B n i) * stereoWeight h x := by
          nlinarith [one_le_stereoWeight h (blowupPt B n i), one_le_stereoWeight h x]
        exact (div_le_iff₀ hh).mp ((hch ▸ div_le_self (norm_nonneg _) hbw1).trans hle)
      apply hcoef
      simp only [h2, ↓reduceIte, h1, sub_self]
    have hbw_u : stereoWeight h u ≤ 17 / 16 := by
      unfold stereoWeight
      have htri : ‖u‖ ≤ ‖u - x‖ + ‖x‖ := by have := norm_add_le (u - x) x; simpa using this
      have h1 : h * ‖u‖ ≤ 1 / 4 := by nlinarith [norm_nonneg u]
      have hsq : 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≤ (17 / 16 : ℝ) ^ 2 := by
        have : (h * ‖u‖) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith
      calc Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) ≤ Real.sqrt ((17 / 16 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 17 / 16 := Real.sqrt_sq (by norm_num)
    have hbw_i : stereoWeight h (blowupPt B n i) ≤ 17 / 16 := by
      unfold stereoWeight
      have htri : ‖blowupPt B n i‖ ≤ ‖blowupPt B n i - x‖ + ‖x‖ := by
        have := norm_add_le (blowupPt B n i - x) x; simpa using this
      have h1 : h * ‖blowupPt B n i‖ ≤ 1 / 4 := by nlinarith [norm_nonneg (blowupPt B n i)]
      have hsq : 1 + h ^ 2 * ‖blowupPt B n i‖ ^ 2 / 4 ≤ (17 / 16 : ℝ) ^ 2 := by
        have : (h * ‖blowupPt B n i‖) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith
      calc Real.sqrt (1 + h ^ 2 * ‖blowupPt B n i‖ ^ 2 / 4)
          ≤ Real.sqrt ((17 / 16 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 17 / 16 := Real.sqrt_sq (by norm_num)
    have hu_wi : 13 ≤ ‖u - blowupPt B n i‖ := by
      have htri : ‖blowupPt B n i - x‖ ≤ ‖blowupPt B n i - u‖ + ‖u - x‖ := by
        have := norm_add_le (blowupPt B n i - u) (u - x); simpa using this
      rw [norm_sub_rev (blowupPt B n i) u] at htri; linarith
    have hch := stereo_chord_dist (B.z n) U hU hh u (blowupPt B n i)
    have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
      stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
    rw [hst_i] at hch
    have hdist_ge : 8 * h ≤ ‖(pu : Amb d) - (B.x n i : Amb d)‖ := by
      have hprod_le : stereoWeight h u * stereoWeight h (blowupPt B n i) ≤ (17 / 16 : ℝ) * (17 / 16) :=
        mul_le_mul hbw_u hbw_i (stereoWeight_pos _ _).le (by norm_num)
      have hdiv_ge : 8 ≤ ‖u - blowupPt B n i‖ / (stereoWeight h u * stereoWeight h (blowupPt B n i)) := by
        rw [le_div_iff₀ (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _))]
        nlinarith
      change 8 * h ≤ ‖stereo (B.z n) U h u - (B.x n i : Amb d)‖
      rw [← le_div_iff₀ hh, hch]; exact hdiv_ge
    have hcoef_le1 : |(if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) -
        χx (blowupPt B n i)| ≤ 1 := by
      have h0 := radBump_nonneg x 16 20 (blowupPt B n i)
      have h1 := radBump_le_one x 16 20 (blowupPt B n i)
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (norm_nonneg _) _))]
    have hrpow_bd : ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s) ≤ (8 * h) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdist_ge (by linarith)
    calc |(if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) - χx (blowupPt B n i)| *
          (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s))
        ≤ 1 * (h ^ s * (8 * h) ^ (-s)) :=
          mul_le_mul hcoef_le1 (mul_le_mul_of_nonneg_left hrpow_bd (Real.rpow_nonneg hh.le _))
            (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (norm_nonneg _) _)) zero_le_one
      _ = (8 : ℝ) ^ (-s) := by
          rw [one_mul, Real.mul_rpow (by norm_num) hh.le, ← mul_assoc,
            mul_comm (h ^ s), mul_assoc, ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Helper Part B for `F_blowup_global_bound`: uniform bound `|R_n n| ≤ C_unif` via recentering at `x`. -/
private lemma recentered_far_limit_bound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s)
    {Cp Cfb : ℝ}
    (hball_n : ∀ (z0 : Ed d) {R : ℝ}, 1 ≤ R → ∀ᶠ n in atTop,
      ((Finset.univ.filter fun i : Fin (B.N n) => ‖blowupPt B n i - z0‖ ≤ R).card : ℝ) ≤
        Cp * KAnom d (B.N n) (B.x n) * R ^ d)
    (hfar_bd : ∀ (N : ℕ) (hN : 2 ≤ N) (x : Fin N → S d), IsMinimizer d s N x →
      ∀ (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d) (_hU : ∀ u : Ed d, ⟪U u, (z : Amb d)⟫ = 0)
        {L R_cut : ℝ}, 4 ≤ L → 4 * L ≤ R_cut → R_cut * hAnom d N x ≤ 1 →
        ∀ u ∈ Metric.closedBall (0 : Ed d) L,
          |Ffar d N s x (by omega) z U R_cut u| ≤
            Cfb * (R_cut ^ d * (1 + 2 * R_cut) ^ ((d : ℝ) - s) + R_cut ^ ((d : ℝ) - s - 1) * L))
    (x u : Ed d) {L : ℝ} (hu_cl : u ∈ Metric.closedBall x 3) :
    let χL : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
    let χx : Ed d → ℝ := radBump x 16 20
    let R_n : ℕ → ℝ := fun n =>
      FfarChi B n L u + (KAnom d (B.N n) (B.x n))⁻¹ *
        ∑ i : Fin (B.N n), (χL (blowupPt B n i) - χx (blowupPt B n i)) *
          ((hAnom d (B.N n) (B.x n)) ^ s *
            ‖stereo (B.z n) (tangentFrame (B.z n)) (hAnom d (B.N n) (B.x n)) u - (B.x n i : Amb d)‖ ^ (-s))
    ∀ᶠ n in atTop,
      |R_n n| ≤ Cfb * ((16 : ℝ) ^ d * (1 + 2 * 16 : ℝ) ^ ((d : ℝ) - s) +
        (16 : ℝ) ^ ((d : ℝ) - s - 1) * 4) + Cp * (20 : ℝ) ^ d * (8 : ℝ) ^ (-s) + 1 := by
  intro χL χx R_n
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hu_x : ‖u - x‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_cl
  let B_rec : ℝ := Cfb * ((16 : ℝ) ^ d * (1 + 2 * 16 : ℝ) ^ ((d : ℝ) - s) +
    (16 : ℝ) ^ ((d : ℝ) - s - 1) * 4)
  let B_ann : ℝ := Cp * (20 : ℝ) ^ d * (8 : ℝ) ^ (-s)
  have hsm : ∀ᶠ n in atTop, hAnom d (B.N n) (B.x n) * (‖x‖ + 25) ≤ 1 / 4 ∧
      16 * hAnom d (B.N n) (B.x n) ≤ 1 := by
    have hpos : (0 : ℝ) < min ((1 / 4 : ℝ) / (‖x‖ + 25)) (1 / 16) := by positivity
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp B.hh_zero) _ hpos
    rw [Filter.eventually_atTop]
    refine ⟨n₀, fun n hn => ?_⟩
    have hlt := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hAnom_pos (by have := B.hN n; omega) (B.x n))] at hlt
    have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
    exact ⟨((lt_div_iff₀ (by positivity : 0 < ‖x‖ + 25)).mp h1).le, by linarith⟩
  filter_upwards [hsm, hball_n x (by norm_num : (1 : ℝ) ≤ 20)] with n ⟨hsm1, hsm16⟩ hcard_x
  set h := hAnom d (B.N n) (B.x n)
  have hh : 0 < h := hAnom_pos (by have := B.hN n; omega) (B.x n)
  have hKpos : 0 < KAnom d (B.N n) (B.x n) :=
    KAnom_pos (by omega) (by have := B.hN n; omega) (B.x n)
  let U := tangentFrame (B.z n)
  have hU := tangentFrame_ortho (B.z n)
  let zx : S d := stereoS (B.z n) U hU h x
  let Ux := tangentFrame zx
  have hUx := tangentFrame_ortho zx
  let pu : S d := stereoS (B.z n) U hU h u
  have hpu_zx : ‖(pu : Amb d) - (zx : Amb d)‖ ≤ 3 * h := by
    have hch := stereo_chord_dist (B.z n) U hU hh u x
    have hbw1 : 1 ≤ stereoWeight h u * stereoWeight h x := by
      nlinarith [one_le_stereoWeight h u, one_le_stereoWeight h x]
    have hdiv : ‖(pu : Amb d) - (zx : Amb d)‖ / h ≤ ‖u - x‖ := by
      change ‖stereo (B.z n) U h u - stereo (B.z n) U h x‖ / h ≤ ‖u - x‖
      rw [hch]; exact div_le_self (norm_nonneg _) hbw1
    exact (div_le_iff₀ hh).mp (hdiv.trans hu_x)
  have hpu_anti : (pu : Amb d) ≠ -(zx : Amb d) := by
    intro heq
    have h2 : ‖(pu : Amb d) - (zx : Amb d)‖ = 2 := by
      have hneg : -(zx : Amb d) - (zx : Amb d) = (-2 : ℝ) • (zx : Amb d) := by
        rw [neg_smul, two_smul, neg_add]; abel
      rw [heq, hneg, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
      simp
    have : 3 * h ≤ 3 / 16 := by linarith
    linarith
  set u' : Ed d := stereoInv zx Ux h (pu : Amb d)
  have hu'_cl : u' ∈ Metric.closedBall (0 : Ed d) 4 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := stereo_dist_center zx Ux hUx hh u'
    rw [stereo_stereoInv zx Ux hUx hh hpu_anti] at h1
    have hws := stereoWeight_stereoInv zx Ux hUx hh hpu_anti
    have hsq := norm_sub_sq_on_sphere pu zx
    have h1c : 1 + ⟪(pu : Amb d), (zx : Amb d)⟫ = 2 - ‖(pu : Amb d) - (zx : Amb d)‖ ^ 2 / 2 := by linarith
    have hle3 : ‖(pu : Amb d) - (zx : Amb d)‖ ≤ 3 / 16 := by linarith
    have hbw_u' : stereoWeight h u' ≤ 4 / 3 := by
      change stereoWeight h (stereoInv zx Ux h (pu : Amb d)) ≤ 4 / 3
      rw [hws]
      have hsq_le : ‖(pu : Amb d) - (zx : Amb d)‖ ^ 2 ≤ (3 / 16 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle3 2
      have hden_ge : 2 - (3 / 16 : ℝ) ^ 2 / 2 ≤ 1 + ⟪(pu : Amb d), (zx : Amb d)⟫ := by
        rw [h1c]; linarith
      have hfrac : 2 / (1 + ⟪(pu : Amb d), (zx : Amb d)⟫) ≤ (4 / 3 : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc Real.sqrt (2 / (1 + ⟪(pu : Amb d), (zx : Amb d)⟫))
          ≤ Real.sqrt ((4 / 3 : ℝ) ^ 2) := Real.sqrt_le_sqrt hfrac
        _ = 4 / 3 := Real.sqrt_sq (by norm_num)
    have hdiv : ‖u'‖ / stereoWeight h u' ≤ 3 := by rw [← h1, div_le_iff₀ hh]; exact hpu_zx
    have hmul := (div_le_iff₀ (stereoWeight_pos h u')).mp hdiv
    nlinarith [stereoWeight_pos h u']
  have hfar_rec : |Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) zx Ux 16 u'| ≤ B_rec :=
    hfar_bd (B.N n) (B.hN n) (B.x n) (B.hmin n) zx Ux hUx le_rfl (by norm_num) hsm16 u' hu'_cl
  have hRn_eq : R_n n = Fpot s (B.x n) (by have := B.hN n; omega) pu -
      (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n), χx (blowupPt B n i) *
        (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) := by
    dsimp [R_n]; unfold FfarChi FnearChi
    have hsimp : ∑ i : Fin (B.N n),
        (χL (blowupPt B n i) * (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) -
          (χL (blowupPt B n i) - χx (blowupPt B n i)) *
            (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s))) =
        ∑ i : Fin (B.N n), χx (blowupPt B n i) *
          (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) :=
      Finset.sum_congr rfl fun i _ => by ring
    change Fpot s (B.x n) (by have := B.hN n; omega) pu -
        (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i : Fin (B.N n), χL (blowupPt B n i) * (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) +
        (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i : Fin (B.N n), (χL (blowupPt B n i) - χx (blowupPt B n i)) *
            (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) = _
    have hsub2 : (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i : Fin (B.N n), χL (blowupPt B n i) * (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) -
        (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i : Fin (B.N n), (χL (blowupPt B n i) - χx (blowupPt B n i)) *
            (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) =
        (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i : Fin (B.N n), χx (blowupPt B n i) *
            (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, hsimp]
    linarith
  have hFfar_eq : Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) zx Ux 16 u' =
      Fpot s (B.x n) (by have := B.hN n; omega) pu -
      (KAnom d (B.N n) (B.x n))⁻¹ *
        ∑ i : Fin (B.N n), (if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) *
          (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) := by
    have h1 := Fpot_stereo_eq_near_add_far s (by have := B.hN n; omega) (B.x n) zx Ux hUx 16 u'
    have hst_u' : stereoS zx Ux hUx h u' = pu := Subtype.ext (stereo_stereoInv zx Ux hUx hh hpu_anti)
    rw [hst_u'] at h1
    have hnear_rew : Fnear d (B.N n) s (B.x n) zx Ux 16 u' =
        (KAnom d (B.N n) (B.x n))⁻¹ *
          ∑ i : Fin (B.N n), (if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) *
            (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) := by
      unfold Fnear
      rw [stereo_stereoInv zx Ux hUx hh hpu_anti]
      have hite : ∑ i : Fin (B.N n), (if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) *
            (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) =
          h ^ s * ∑ i ∈ nearIdx d (B.N n) (B.x n) zx 16, ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s) := by
        rw [Finset.mul_sum, show nearIdx d (B.N n) (B.x n) zx 16 =
            Finset.univ.filter (fun i => i ∈ nearIdx d (B.N n) (B.x n) zx 16) by ext i; simp,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by
          by_cases hmem : i ∈ nearIdx d (B.N n) (B.x n) zx 16 <;> simp [hmem]
      rw [hite]; ring
    linarith
  let S20 := Finset.univ.filter (fun i : Fin (B.N n) => ‖blowupPt B n i - x‖ ≤ 20)
  have hbw_x : stereoWeight h x ≤ 17 / 16 := by
    unfold stereoWeight
    have h1 : h * ‖x‖ ≤ 1 / 4 := by nlinarith [norm_nonneg x]
    have hsq : 1 + h ^ 2 * ‖x‖ ^ 2 / 4 ≤ (17 / 16 : ℝ) ^ 2 := by
      have : (h * ‖x‖) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    calc Real.sqrt (1 + h ^ 2 * ‖x‖ ^ 2 / 4) ≤ Real.sqrt ((17 / 16 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 17 / 16 := Real.sqrt_sq (by norm_num)
  have hnear16_in_S20 : ∀ i : Fin (B.N n), i ∈ nearIdx d (B.N n) (B.x n) zx 16 → i ∈ S20 := by
    intro i hi
    simp only [nearIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [S20, Finset.mem_filter, Finset.mem_univ, true_and]
    have hzx_z : ‖(zx : Amb d) - (B.z n : Amb d)‖ ≤ ‖x‖ * h := by
      have h1 := stereo_dist_center (B.z n) U hU hh x
      exact (div_le_iff₀ hh).mp (h1 ▸ div_le_self (norm_nonneg _) (one_le_stereoWeight h x))
    have hxi_z : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤ 1 / 4 := by
      have htri : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ≤
          ‖(B.x n i : Amb d) - (zx : Amb d)‖ + ‖(zx : Amb d) - (B.z n : Amb d)‖ := by
        have := norm_add_le ((B.x n i : Amb d) - (zx : Amb d)) ((zx : Amb d) - (B.z n : Amb d))
        simpa using this
      have : (16 + ‖x‖) * h ≤ h * (‖x‖ + 25) := by nlinarith
      linarith
    have hbw_i : stereoWeight h (blowupPt B n i) ≤ 17 / 16 := by
      have hws := stereoWeight_stereoInv (B.z n) U hU hh (B.hanti n i)
      have hsq := norm_sub_sq_on_sphere (B.x n i) (B.z n)
      have h1c : 1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫ =
          2 - ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ^ 2 / 2 := by linarith
      have hsq_le : ‖(B.x n i : Amb d) - (B.z n : Amb d)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxi_z 2
      have hden_ge : 2 - (1 / 4 : ℝ) ^ 2 / 2 ≤ 1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫ := by
        rw [h1c]; linarith
      have hfrac : 2 / (1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫) ≤ (17 / 16 : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      change stereoWeight h (stereoInv (B.z n) U h (B.x n i : Amb d)) ≤ 17 / 16
      rw [hws]
      calc Real.sqrt (2 / (1 + ⟪(B.x n i : Amb d), (B.z n : Amb d)⟫))
          ≤ Real.sqrt ((17 / 16 : ℝ) ^ 2) := Real.sqrt_le_sqrt hfrac
        _ = 17 / 16 := Real.sqrt_sq (by norm_num)
    have hch := stereo_chord_dist (B.z n) U hU hh (blowupPt B n i) x
    have hst_i : stereo (B.z n) U h (blowupPt B n i) = (B.x n i : Amb d) :=
      stereo_stereoInv (B.z n) U hU hh (B.hanti n i)
    rw [hst_i] at hch
    have hdiv : ‖blowupPt B n i - x‖ / (stereoWeight h (blowupPt B n i) * stereoWeight h x) ≤ 16 := by
      rw [← hch, div_le_iff₀ hh]; exact hi
    have hmul := (div_le_iff₀ (mul_pos (stereoWeight_pos _ _) (stereoWeight_pos _ _))).mp hdiv
    nlinarith [stereoWeight_pos h (blowupPt B n i), stereoWeight_pos h x]
  have hdiff_ann : |R_n n - Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) zx Ux 16 u'| ≤ B_ann := by
    rw [hRn_eq, hFfar_eq]
    have hsub_eq : (Fpot s (B.x n) (by have := B.hN n; omega) pu -
          (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n), χx (blowupPt B n i) *
            (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s))) -
        (Fpot s (B.x n) (by have := B.hN n; omega) pu -
          (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n),
            (if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) *
              (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s))) =
        (KAnom d (B.N n) (B.x n))⁻¹ * ∑ i : Fin (B.N n),
          ((if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) - χx (blowupPt B n i)) *
            (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) := by
      rw [sub_sub_sub_cancel_left, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hKpos)]
    have hsupp_S20 : ∑ i : Fin (B.N n),
        ((if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) - χx (blowupPt B n i)) *
          (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) =
        ∑ i ∈ S20,
        ((if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) - χx (blowupPt B n i)) *
          (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hnot_near : i ∉ nearIdx d (B.N n) (B.x n) zx 16 := fun hmem => hi (hnear16_in_S20 i hmem)
      simp only [S20, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      dsimp only [χx]
      simp only [hnot_near, ↓reduceIte]
      rw [radBump_eq_zero x (r₁ := 16) (r₂ := 20) (by norm_num) hi.le, sub_self, zero_mul]
    rw [hsupp_S20]
    have hterm_20 : ∀ i ∈ S20,
        |((if i ∈ nearIdx d (B.N n) (B.x n) zx 16 then (1 : ℝ) else 0) - χx (blowupPt B n i)) *
          (h ^ s * ‖(pu : Amb d) - (B.x n i : Amb d)‖ ^ (-s))| ≤ (8 : ℝ) ^ (-s) := fun i hi => by
      simp only [S20, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact recentered_annulus_term_le hs0 B n x u hu_x hsm1 i hi
    have hcard_div20 : (S20.card : ℝ) / KAnom d (B.N n) (B.x n) ≤ Cp * (20 : ℝ) ^ d := by
      rw [div_le_iff₀ hKpos]; linarith [hcard_x]
    calc (KAnom d (B.N n) (B.x n))⁻¹ * |∑ i ∈ S20, _|
        ≤ (KAnom d (B.N n) (B.x n))⁻¹ * ∑ _i ∈ S20, (8 : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_20))
            (inv_nonneg.mpr hKpos.le)
      _ = ((S20.card : ℝ) / KAnom d (B.N n) (B.x n)) * (8 : ℝ) ^ (-s) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Cp * (20 : ℝ) ^ d) * (8 : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right hcard_div20 (Real.rpow_nonneg (by norm_num) _)
      _ = B_ann := rfl
  have htri : |R_n n| ≤ |R_n n - Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) zx Ux 16 u'| +
      |Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) zx Ux 16 u'| := by
    calc |R_n n| = |(R_n n - Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) zx Ux 16 u') +
            Ffar d (B.N n) s (B.x n) (by have := B.hN n; omega) zx Ux 16 u'| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  dsimp [B_rec, B_ann] at hfar_rec hdiff_ann ⊢
  linarith

/-- Global uniform boundedness, nonnegativity, and window consistency of `F_blowup` (§3). -/
theorem F_blowup_global_bound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (B : BlowupSeq d s) :
    ∃ M : ℝ, 0 < M ∧
      (∀ x : Ed d, 0 ≤ F_blowup hd hs_gt hsd B x ∧ F_blowup hd hs_gt hsd B x ≤ M) ∧
      (∀ {L : ℝ} (hL : 4 ≤ L), ∀ x ∈ Metric.closedBall (0 : Ed d) L,
        FnearLimENN hd B L x ≠ ⊤ ∧
        F_blowup hd hs_gt hsd B x = F_lim hd hs_gt hsd B hL x) := by
  have : (blowupMeasure hd B).Regular := blowupMeasure_regular hd B
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let μ := blowupMeasure hd B
  obtain ⟨c_pos, hc_pos, hμ_pos⟩ := blowupMeasure_closedBall_pos hd B
  obtain ⟨Cp, hCp, hball_n⟩ := blowupPt_card_ball_le hd B
  obtain ⟨Cfb, hCfb, hfar_bd⟩ := Ffar_abs_le_on_ball hd hs_gt hsd
  -- Uniform constant C_unif for recentered far-field at scale L' = 4, R_cut' = 16
  let B_rec : ℝ := Cfb * ((16 : ℝ) ^ d * (1 + 2 * 16 : ℝ) ^ ((d : ℝ) - s) +
    (16 : ℝ) ^ ((d : ℝ) - s - 1) * 4)
  let B_ann : ℝ := Cp * (20 : ℝ) ^ d * (8 : ℝ) ^ (-s)
  let C_unif : ℝ := B_rec + B_ann + 1
  have hCunif_pos : 0 < C_unif := by positivity
  -- Key claim: for EVERY x : Ed d, FnearLimENN B L x ≠ ⊤ and 0 ≤ F_lim B L x ≤ (2^s + 1) * C_unif
  -- for L = max 4 (‖x‖ + 8).
  have hpoint : ∀ x : Ed d,
      let L : ℝ := max 4 (‖x‖ + 8)
      FnearLimENN hd B L x ≠ ⊤ ∧
      0 ≤ F_lim hd hs_gt hsd B (le_max_left 4 (‖x‖ + 8)) x ∧
      F_lim hd hs_gt hsd B (le_max_left 4 (‖x‖ + 8)) x ≤ ((2 : ℝ) ^ s + 1) * C_unif := by
    intro x L
    have hL : 4 ≤ L := le_max_left _ _
    have hx_L : ‖x‖ + 8 ≤ L := le_max_right _ _
    -- Pick nearest support point y ∈ measSupp μ ∩ closedBall x 3
    have hne_supp : (measSupp μ ∩ Metric.closedBall x 3).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : Metric.closedBall x 3 ⊆ (measSupp μ)ᶜ := fun w hw hmem => by
        have : w ∈ measSupp μ ∩ Metric.closedBall x 3 := ⟨hmem, hw⟩
        rw [hempty] at this; exact this
      have hzero : μ (Metric.closedBall x 3) = 0 :=
        le_antisymm ((measure_mono hsub).trans (measure_compl_measSupp μ).le) bot_le
      have hge := hμ_pos x
      rw [hzero] at hge
      exact not_lt.mpr hge (ENNReal.ofReal_pos.mpr hc_pos)
    have hcomp_supp : IsCompact (measSupp μ ∩ Metric.closedBall x 3) :=
      (isCompact_closedBall x 3).inter_left (isClosed_measSupp μ)
    obtain ⟨y, ⟨hy_supp, hy_cl⟩, hy_min⟩ :=
      hcomp_supp.exists_isMinOn hne_supp (continuous_id.sub continuous_const).norm.continuousOn
    have hy_x : ‖y - x‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cl
    -- For EVERY w ∈ measSupp μ, ‖y - w‖ ≤ 2 * ‖x - w‖
    have hdist_cmp : ∀ w ∈ measSupp μ, ‖y - w‖ ≤ 2 * ‖x - w‖ := by
      intro w hw
      have hxy_le : ‖y - x‖ ≤ ‖w - x‖ := by
        by_cases hw3 : w ∈ Metric.closedBall x 3
        · exact hy_min ⟨hw, hw3⟩
        · have : 3 < ‖w - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hw3
          linarith
      have htri : ‖y - w‖ ≤ ‖y - x‖ + ‖x - w‖ := by
        have := norm_add_le (y - x) (x - w); simpa using this
      rw [norm_sub_rev w x] at hxy_le
      linarith
    have hx_ball : x ∈ Metric.ball (0 : Ed d) L := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hy_ball : y ∈ Metric.ball (0 : Ed d) L := by
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by have := norm_add_le (y - x) x; simpa using this
      linarith
    obtain ⟨hy_fin, hy_zero⟩ := F_lim_support_contact hd hs_gt hsd B hL hy_ball hy_supp
    -- Compare χ_x = radBump x 16 20 against χ_L = radBump 0 (4*L) (5*L)
    let χL : Ed d → ℝ := radBump (0 : Ed d) (4 * L) (5 * L)
    let χx : Ed d → ℝ := radBump x 16 20
    have hχx_le_L : ∀ w : Ed d, χx w ≤ χL w := fun w => by
      by_cases hw : ‖w - x‖ ≤ 20
      · have hw4L : ‖w‖ ≤ 4 * L := by
          have htri : ‖w‖ ≤ ‖w - x‖ + ‖x‖ := by have := norm_add_le (w - x) x; simpa using this
          linarith
        dsimp only [χx, χL]
        rw [radBump_eq_one (0 : Ed d) (r₁ := 4 * L) (r₂ := 5 * L) (by linarith) (by rw [sub_zero]; exact hw4L)]
        exact radBump_le_one _ _ _ _
      · push Not at hw
        dsimp only [χx, χL]
        rw [radBump_eq_zero x (r₁ := 16) (r₂ := 20) (by norm_num) hw.le]
        exact radBump_nonneg _ _ _ _
    -- For u ∈ closedBall x 3, combine Part A and Part B
    have hR_bound : ∀ u ∈ Metric.closedBall x 3,
        ∃ R_u : ℝ, |R_u| ≤ C_unif ∧
          FnearLimENN hd B L u =
            (∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂μ) +
              ENNReal.ofReal (R_u - FfarLim hd hs_gt hsd B hL u) ∧
          0 ≤ R_u - FfarLim hd hs_gt hsd B hL u := by
      intro u hu_cl
      let gu : Ed d → ℝ := fun w => (χL w - χx w) * ‖u - w‖ ^ (-s)
      have hgu_nn : ∀ w : Ed d, 0 ≤ gu w := fun w =>
        mul_nonneg (sub_nonneg.mpr (hχx_le_L w)) (Real.rpow_nonneg (norm_nonneg _) _)
      obtain ⟨hgu_int, hgu_dist, ht_Rn⟩ := recentered_far_limit_tendsto hd hs_gt hsd B x u hL hx_L hu_cl
      have hRn_ev := recentered_far_limit_bound hd hs_gt hsd B hball_n hfar_bd x u (L := L) hu_cl
      let R_u : ℝ := FfarLim hd hs_gt hsd B hL u + ∫ w : Ed d, gu w ∂μ
      have hRu_bd : |R_u| ≤ C_unif := le_of_tendsto ht_Rn.abs (blowupUF_le_atTop hRn_ev)
      have henn_split : FnearLimENN hd B L u =
          (∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖u - w‖) ^ (-s) ∂μ) +
            ENNReal.ofReal (R_u - FfarLim hd hs_gt hsd B hL u) := by
        have hsub_eq : R_u - FfarLim hd hs_gt hsd B hL u = ∫ w : Ed d, gu w ∂μ := by dsimp [R_u]; ring
        rw [hsub_eq, ofReal_integral_eq_lintegral_ofReal hgu_int (ae_of_all _ hgu_nn)]
        unfold FnearLimENN
        have hmeas_chix : Measurable (fun w : Ed d =>
            ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖u - w‖) ^ (-s)) :=
          (ENNReal.measurable_ofReal.comp (continuous_radBump _ _ _).measurable).mul
            ((ENNReal.measurable_ofReal.comp (continuous_const.sub continuous_id).norm.measurable).pow_const (-s))
        rw [← lintegral_add_left hmeas_chix]
        refine lintegral_congr fun w => ?_
        by_cases hw : χL w - χx w = 0
        · have heqχ : χL w = χx w := by linarith
          simp [heqχ, χL, χx]
        · have hpos : 0 < ‖u - w‖ := lt_of_lt_of_le (by norm_num) (hgu_dist w hw)
          dsimp only [χL, χx] at hχx_le_L ⊢
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr (hχx_le_L w)),
            ← ENNReal.ofReal_rpow_of_pos hpos, ← add_mul,
            ← ENNReal.ofReal_add (radBump_nonneg _ _ _ _) (sub_nonneg.mpr (hχx_le_L w))]
          congr 2; ring
      exact ⟨R_u, hRu_bd, henn_split, by dsimp only [R_u]; rw [add_sub_cancel_left]; exact integral_nonneg hgu_nn⟩
    -- Apply hR_bound at y and x!
    obtain ⟨Ry, hRy_bd, hy_split, hy_diff_nn⟩ := hR_bound y hy_cl
    obtain ⟨Rx, hRx_bd, hx_split, hx_diff_nn⟩ := hR_bound x (Metric.mem_closedBall_self (by norm_num))
    -- From F_lim B L y = 0, ∫⁻ χx * ‖y - w‖^(-s) ≤ ENNReal.ofReal C_unif
    have hy_loc_le : (∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖y - w‖) ^ (-s) ∂μ) ≤
        ENNReal.ofReal C_unif := by
      have hfin_loc : (∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖y - w‖) ^ (-s) ∂μ) ≠ ⊤ := by
        rw [hy_split] at hy_fin; exact (ENNReal.add_ne_top.mp hy_fin).1
      have hreal_eq : (∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖y - w‖) ^ (-s) ∂μ).toReal + Ry = 0 := by
        unfold F_lim at hy_zero
        rw [hy_split, ENNReal.toReal_add hfin_loc ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hy_diff_nn] at hy_zero
        linarith
      have hle_real : (∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖y - w‖) ^ (-s) ∂μ).toReal ≤ C_unif := by
        linarith [(abs_le.mp hRy_bd).1]
      rw [← ENNReal.ofReal_toReal hfin_loc]
      exact ENNReal.ofReal_le_ofReal hle_real
    -- By nearest-support comparison ‖y - w‖ ≤ 2 * ‖x - w‖ on measSupp μ:
    -- ∫⁻ χx * ‖x - w‖^(-s) ≤ ENNReal.ofReal (2^s * C_unif)
    have hx_loc_le : (∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖x - w‖) ^ (-s) ∂μ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ s * C_unif) := by
      have hae_supp : ∀ᵐ w ∂μ, w ∈ measSupp μ := mem_ae_iff.mpr (measure_compl_measSupp μ)
      have hmono_pt : ∀ᵐ w ∂μ,
          ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖x - w‖) ^ (-s) ≤
            ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖y - w‖) ^ (-s)) := by
        filter_upwards [hae_supp] with w hw
        have h2 := hdist_cmp w hw
        have hrpow_le : (ENNReal.ofReal ‖x - w‖) ^ (-s) ≤
            ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal ‖y - w‖) ^ (-s) := by
          rcases eq_or_lt_of_le (norm_nonneg (x - w)) with hx0 | hxpos
          · have hy0 : ‖y - w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
            rw [← hx0, hy0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
          · have hy_le : ‖y - w‖ ≤ 2 * ‖x - w‖ := h2
            rcases eq_or_lt_of_le (norm_nonneg (y - w)) with hy0 | hypos
            · rw [← hy0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
                ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
            · rw [ENNReal.ofReal_rpow_of_pos hxpos, ENNReal.ofReal_rpow_of_pos hypos,
                ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := Real.rpow_le_rpow_of_nonpos hypos hy_le (by linarith : -s ≤ 0)
              rw [Real.mul_rpow (by norm_num) hxpos.le, Real.rpow_neg (by norm_num)] at h1
              have h2p : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
              calc ‖x - w‖ ^ (-s) = (2 : ℝ) ^ s * (((2 : ℝ) ^ s)⁻¹ * ‖x - w‖ ^ (-s)) := by
                    field_simp [h2p.ne']
                _ ≤ (2 : ℝ) ^ s * ‖y - w‖ ^ (-s) := mul_le_mul_of_nonneg_left h1 h2p.le
        calc ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖x - w‖) ^ (-s)
            ≤ ENNReal.ofReal (χx w) * (ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal ‖y - w‖) ^ (-s)) :=
              mul_le_mul' le_rfl hrpow_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ s) * (ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖y - w‖) ^ (-s)) := by ring
      calc ∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖x - w‖) ^ (-s) ∂μ
          ≤ ∫⁻ w : Ed d, ENNReal.ofReal ((2 : ℝ) ^ s) *
              (ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖y - w‖) ^ (-s)) ∂μ := lintegral_mono_ae hmono_pt
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) *
              ∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖y - w‖) ^ (-s) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal C_unif := mul_le_mul' le_rfl hy_loc_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ s * C_unif) := (ENNReal.ofReal_mul (by positivity)).symm
    have hx_loc_fin : (∫⁻ w : Ed d, ENNReal.ofReal (χx w) * (ENNReal.ofReal ‖x - w‖) ^ (-s) ∂μ) ≠ ⊤ :=
      (lt_of_le_of_lt hx_loc_le ENNReal.ofReal_lt_top).ne
    have hx_fin : FnearLimENN hd B L x ≠ ⊤ := by
      rw [hx_split]; exact ENNReal.add_ne_top.mpr ⟨hx_loc_fin, ENNReal.ofReal_ne_top⟩
    have hx_up : F_lim hd hs_gt hsd B hL x ≤ ((2 : ℝ) ^ s + 1) * C_unif := by
      unfold F_lim
      rw [hx_split, ENNReal.toReal_add hx_loc_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx_diff_nn]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx_loc_le
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      have h2 := (abs_le.mp hRx_bd).2
      linarith
    have hx_nn : 0 ≤ F_lim hd hs_gt hsd B hL x := by
      have havg := F_lim_ball_avg_tendsto hd hs_gt hsd B hL hx_ball hx_fin
      refine ge_of_tendsto havg ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (by simpa [Metric.mem_ball, dist_zero_right] using hx_ball))] with ε ⟨_, hε_lt⟩
      have hsub : Metric.ball x ε ⊆ Metric.ball (0 : Ed d) L := fun u hu => by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hu ⊢
        have htri : ‖u‖ ≤ ‖u - x‖ + ‖x‖ := by have := norm_add_le (u - x) x; simpa using this
        linarith
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (F_lim_setIntegral_nonneg hd hs_gt hsd B hL measurableSet_ball hsub)
    exact ⟨hx_fin, hx_nn, hx_up⟩
  -- Deduce consistency and global bounds for F_blowup across ALL windows L ≥ 4
  refine ⟨((2 : ℝ) ^ s + 1) * C_unif, by positivity, ?_, ?_⟩
  · intro x
    obtain ⟨hx_fin8, hx_nn8, hx_up8⟩ := hpoint x
    have hx_cl : x ∈ Metric.closedBall (0 : Ed d) (max 4 (‖x‖ + 2)) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_right 4 (‖x‖ + 2)]
    have hle : max 4 (‖x‖ + 2) ≤ max 4 (‖x‖ + 8) := max_le_max_left 4 (by linarith)
    obtain ⟨hiff, heq⟩ := F_lim_consistent hd hs_gt hsd B (le_max_left 4 (‖x‖ + 2)) hle hx_cl
    have hx_fin2 : FnearLimENN hd B (max 4 (‖x‖ + 2)) x ≠ ⊤ := hiff.mpr hx_fin8
    have hval : F_blowup hd hs_gt hsd B x = F_lim hd hs_gt hsd B (le_max_left 4 (‖x‖ + 8)) x :=
      heq hx_fin2
    rw [hval]; exact ⟨hx_nn8, hx_up8⟩
  · intro L hL x hx
    obtain ⟨hx_fin8, _, _⟩ := hpoint x
    let Lbig := max L (max 4 (‖x‖ + 8))
    have hL_le : L ≤ Lbig := le_max_left _ _
    have h8_le : max 4 (‖x‖ + 8) ≤ Lbig := le_max_right _ _
    have h2_le : max 4 (‖x‖ + 2) ≤ Lbig := le_trans (max_le_max_left 4 (by linarith)) h8_le
    have hx_cl8 : x ∈ Metric.closedBall (0 : Ed d) (max 4 (‖x‖ + 8)) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_right 4 (‖x‖ + 8)]
    have hx_cl2 : x ∈ Metric.closedBall (0 : Ed d) (max 4 (‖x‖ + 2)) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_right 4 (‖x‖ + 2)]
    obtain ⟨hiff8, heq8⟩ := F_lim_consistent hd hs_gt hsd B (le_max_left 4 (‖x‖ + 8)) h8_le hx_cl8
    obtain ⟨hiffL, heqL⟩ := F_lim_consistent hd hs_gt hsd B hL hL_le hx
    obtain ⟨hiff2, heq2⟩ := F_lim_consistent hd hs_gt hsd B (le_max_left 4 (‖x‖ + 2)) h2_le hx_cl2
    have hfin_big : FnearLimENN hd B Lbig x ≠ ⊤ := hiff8.mp hx_fin8
    have hfin_L : FnearLimENN hd B L x ≠ ⊤ := hiffL.mpr hfin_big
    have hfin_2 : FnearLimENN hd B (max 4 (‖x‖ + 2)) x ≠ ⊤ := hiff2.mpr hfin_big
    refine ⟨hfin_L, ?_⟩
    unfold F_blowup
    rw [heq2 hfin_2, heqL hfin_L]


end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3cContactAndBound
