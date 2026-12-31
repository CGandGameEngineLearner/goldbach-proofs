import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bGeomOps
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5aStressOps
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5aLinErr
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5bStressLocal
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5bStressAvg
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5cFarFirstVar

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion

/-! ## Section 1: Linearity, Small-Scale Base Bound, and Radial-Extension Continuity -/

private lemma gamma_le_half_and_lt_aexp {d : ℕ} {s p γ : ℝ}
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2)) :
    γ ≤ 1 / 2 ∧ γ < 1 ∧ γ < 2 * p - ((d : ℝ) - s) := by
  by_cases ha : 2 * p - ((d : ℝ) - s) ≤ 1
  · have h1 := hγ_hi.1 ha
    exact ⟨by linarith, by linarith, by linarith⟩
  · push Not at ha
    have h2 := hγ_hi.2 ha
    exact ⟨h2, by linarith, by linarith⟩

private lemma stressRem_sub_cutoff {d N : ℕ} (x : Fin N → S d) (s T W : ℝ)
    (A : Amb d → (Amb d →L[ℝ] Amb d)) :
    stressRem d N x s T A - stressRem d N x s W A =
      stressOp d N x s T A - stressOp d N x s W A := by
  unfold stressRem; ring

private lemma stressRem_finset_sum_bd {ι : Type*} {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → S d} {s T : ℝ} (hsd : s < (d : ℝ))
    (S_f : Finset ι) (F : ι → Amb d → (Amb d →L[ℝ] Amb d)) (M_F : ι → ℝ)
    (hM_nn : ∀ u ∈ S_f, 0 ≤ M_F u)
    (hF_meas : ∀ u ∈ S_f, Measurable (F u))
    (hF_bd : ∀ u ∈ S_f, ∀ y : Amb d, ‖F u y‖ ≤ M_F u) :
    stressRem d N x s T (fun y => ∑ u ∈ S_f, F u y) =
      ∑ u ∈ S_f, stressRem d N x s T (F u) := by
  classical
  induction S_f using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact stressRem_zero x s T
  | @insert a S' ha ih =>
    have hMa : 0 ≤ M_F a := hM_nn a (Finset.mem_insert_self a S')
    have hMS' : 0 ≤ ∑ u ∈ S', M_F u :=
      Finset.sum_nonneg fun u hu => hM_nn u (Finset.mem_insert_of_mem hu)
    have hFa_m : Measurable (F a) := hF_meas a (Finset.mem_insert_self a S')
    have hFS'_m : Measurable (fun y => ∑ u ∈ S', F u y) :=
      Finset.measurable_sum S' fun u hu => hF_meas u (Finset.mem_insert_of_mem hu)
    have hFS'_bd : ∀ y : Amb d, ‖∑ u ∈ S', F u y‖ ≤ ∑ u ∈ S', M_F u := fun y =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => hF_bd u (Finset.mem_insert_of_mem hu) y)
    have hsum_eq : (fun y => ∑ u ∈ insert a S', F u y) =
        fun y => F a y + ∑ u ∈ S', F u y := funext fun y => Finset.sum_insert ha
    rw [hsum_eq, stressRem_add hd hN hsd hMa hMS' hFa_m hFS'_m
      (hF_bd a (Finset.mem_insert_self a S')) hFS'_bd, Finset.sum_insert ha,
      ih (fun u hu => hM_nn u (Finset.mem_insert_of_mem hu))
         (fun u hu => hF_meas u (Finset.mem_insert_of_mem hu))
         (fun u hu => hF_bd u (Finset.mem_insert_of_mem hu))]

private lemma radExt_cont_and_norm_le {d : ℕ} (hd : 2 ≤ d) {R T B : ℝ} {x₀ : Amb d}
    {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hR : 0 < R) (hx₀ : ‖x₀‖ = R) (hT_pos : 0 < T) (hTR : T ≤ Part4bGeomOps.c_geom d * R)
    (hB : 0 ≤ B) (hA_cont : Continuous A) (hA_bd : ∀ y : Amb d, ‖A y‖ ≤ B) :
    Continuous (Part4bGeomOps.radExt R x₀ T A) ∧
      ∀ y : Amb d, ‖Part4bGeomOps.radExt R x₀ T A y‖ ≤ B := by
  have hc_geom_le : Part4bGeomOps.c_geom d ≤ 1 / 64 := by
    unfold Part4bGeomOps.c_geom
    have := c_ea'_le_one_eighth hd
    linarith
  have h5T : 5 * T < R := by nlinarith
  have hbd : ∀ y : Amb d, ‖Part4bGeomOps.radExt R x₀ T A y‖ ≤ B := fun y => by
    unfold Part4bGeomOps.radExt
    split_ifs with hy
    · rw [norm_zero]; exact hB
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (stressChi_nonneg _)]
      exact (mul_le_mul (stressChi_le_one _) (hA_bd _) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  refine ⟨continuous_iff_continuousAt.mpr fun y => ?_, hbd⟩
  by_cases hy : ‖y - x₀‖ < 5 * T
  · have hopen : IsOpen (Metric.ball x₀ (5 * T)) := Metric.isOpen_ball
    have hy_mem : y ∈ Metric.ball x₀ (5 * T) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hne : ∀ w ∈ Metric.ball x₀ (5 * T), w ≠ 0 := fun w hw h0 => by
      have hw1 : ‖w - x₀‖ < 5 * T := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      rw [h0, zero_sub, norm_neg, hx₀] at hw1; linarith
    have hev : Part4bGeomOps.radExt R x₀ T A =ᶠ[𝓝 y]
        fun w : Amb d => stressChi (‖w - x₀‖ / (2 * T)) • A ((R / ‖w‖) • w) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy_mem) fun w hw => by
        simp [Part4bGeomOps.radExt, hne w hw]
    refine ContinuousAt.congr ?_ hev.symm
    have hchi_c : ContinuousAt (fun w : Amb d => stressChi (‖w - x₀‖ / (2 * T))) y :=
      (stressChi_contDiff.continuous.comp ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const _)).continuousAt
    have hproj_c : ContinuousAt (fun w : Amb d => (R / ‖w‖) • w) y :=
      (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr (hne y hy_mem))).smul continuousAt_id
    exact hchi_c.smul (hA_cont.continuousAt.comp hproj_c)
  · push Not at hy
    have hopen : IsOpen {w : Amb d | 4 * T < ‖w - x₀‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hy_mem : y ∈ {w : Amb d | 4 * T < ‖w - x₀‖} := by change 4 * T < ‖y - x₀‖; linarith
    have hev : Part4bGeomOps.radExt R x₀ T A =ᶠ[𝓝 y] fun _ => (0 : Amb d →L[ℝ] Amb d) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy_mem) fun w hw => by
        have hw' : 4 * T < ‖w - x₀‖ := hw
        have hchi0 : stressChi (‖w - x₀‖ / (2 * T)) = 0 :=
          stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith)
        unfold Part4bGeomOps.radExt
        split_ifs
        · rfl
        · rw [hchi0]; ext u; simp
    exact continuousAt_const.congr hev.symm

/-- Unit-cutoff stress bound: `|stressOp d N x s 1 A| ≤ C_sh * (2 * C_cnt + C_vol) * B * T ^ d`. -/
private lemma stressOp_unit_scale_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_pos : 0 < s) (hsd : s < (d : ℝ)) (m_ord : ℕ)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) :
    ∃ C_u : ℝ, 0 < C_u ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T B : ℝ} (_ : 1 ≤ T)
        {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₀ T B A),
        |stressOp d N x s 1 A| ≤ C_u * B * T ^ d := by
  obtain ⟨C_sh, hC_sh, hsh⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_vol, C_cnt, hC_vol, hC_cnt, hvc⟩ := ball_vol_and_pts_card_bounds hd hc_sep
  refine ⟨C_sh * (2 * C_cnt + C_vol), by positivity, fun {N x} hcfg {x₀} hx₀ {T B} hT1 {A} hA => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hB : 0 ≤ B := hA.1
  have hA_norm : ∀ y : Amb d, ‖A y‖ ≤ B := fun y => by
    have h0 := hA.2.2.2.2 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
  let E₁ : Set (Amb d) := Metric.closedBall x₀ T
  let E₂ : Set (Amb d) := Metric.closedBall x₀ (3 * T)
  have hS1_eq : stressOp d N x s 1 A = ptsDoubleOn d N N N x x E₁ E₂ (stressKernel s 1 A) := by
    unfold stressOp
    rw [← ptsDoubleOn_univ_eq_nuDouble hcfg.hmin.1]
    refine ptsDoubleOn_congr_sets hd (Set.subset_univ E₁) (Set.subset_univ E₂) fun y₁ y₂ _ _ _ hne => ?_
    have h1 : R • (y₁ : Amb d) ∈ E₁ := by
      by_contra hnot
      have hgt : T < ‖R • (y₁ : Amb d) - x₀‖ := by
        simpa [E₁, Metric.mem_closedBall, dist_eq_norm, not_le] using hnot
      exact hne (by dsimp only [stressKernel]; rw [hA.2.2.1 _ hgt, zero_apply, inner_zero_left, mul_zero])
    have h2 : R • (y₂ : Amb d) ∈ E₂ := by
      by_contra hnot
      have hgt : 3 * T < ‖R • (y₂ : Amb d) - x₀‖ := by
        simpa [E₂, Metric.mem_closedBall, dist_eq_norm, not_le] using hnot
      have hle1 : ‖R • (y₁ : Amb d) - x₀‖ ≤ T := by simpa [E₁, Metric.mem_closedBall, dist_eq_norm] using h1
      have htri := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - x₀)
      rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at htri
      have hdist2 : 2 ≤ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / 1 := by rw [div_one]; linarith
      exact hne (by dsimp only [stressKernel]; rw [stressChi_zero_of_two_le hdist2, zero_mul, zero_mul])
    exact ⟨h1, h2⟩
  rw [hS1_eq]
  have hvcT := hvc hcfg hx₀ hT1
  have hdom : ∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ E₁ → R • (y₂ : Amb d) ∈ E₂ → y₁ ≠ y₂ →
      |stressKernel s 1 A (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤
        B * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) := fun y₁ y₂ _ _ hne => by
    let a := R • (y₁ : Amb d); let b := R • (y₂ : Amb d)
    have hab : a ≠ b := fun h => hne (Subtype.ext (smul_right_injective (Amb d) hR_pos.ne' h))
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have hinn : |⟪A a (a - b), a - b⟫_ℝ| ≤ B * ‖a - b‖ ^ 2 := by
      calc |⟪A a (a - b), a - b⟫_ℝ|
          ≤ ‖A a (a - b)‖ * ‖a - b‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A a‖ * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right ((A a).le_opNorm _) (norm_nonneg _)
        _ ≤ (B * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA_norm a) (norm_nonneg _)) (norm_nonneg _)
        _ = B * ‖a - b‖ ^ 2 := by ring
    have hpow : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
      rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
    dsimp only [stressKernel, shortRieszK]
    rw [div_one, abs_mul, abs_mul, abs_of_nonneg (stressChi_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc stressChi ‖a - b‖ * ‖a - b‖ ^ (-s - 2) * |⟪A a (a - b), a - b⟫_ℝ|
        ≤ stressChi ‖a - b‖ * ‖a - b‖ ^ (-s - 2) * (B * ‖a - b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinn (mul_nonneg (stressChi_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = B * (stressChi ‖a - b‖ * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2)) := by ring
      _ = B * (stressChi ‖a - b‖ * ‖a - b‖ ^ (-s)) := by rw [hpow]
  have hsh_b := hsh hcfg.hN Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet
    (M₁ := C_cnt * T ^ d) (M₂ := C_cnt * T ^ d) (V₁ := C_vol * T ^ d) (M_sh := B)
    (by positivity) (by positivity) (by positivity) hB hdom
    (fun i j hij _ _ => sep_rescaled hcfg hij)
    (fun i j hij _ _ => sep_rescaled hcfg hij)
    (fun i j hij _ _ => sep_rescaled hcfg (fun h => hij (by rw [h])))
    (hvcT.2 hT1 (by linarith)) (hvcT.2 (by linarith) le_rfl) hvcT.1
  refine hsh_b.trans_eq ?_; ring

/-- Small-scale base bound: for `1 ≤ T ≤ T_max` (`T ≤ 3 * R`), `|stressRem T A| ≤ C_base * B * T^(d - γ)`. -/
private lemma stressRem_small_scale_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hγ_pos : 0 < γ)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc)
    (T_max : ℝ) (hT_max : 1 ≤ T_max) :
    ∃ C_base : ℝ, 0 < C_base ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T B : ℝ} (_ : 1 ≤ T) (_ : T ≤ T_max) (_ : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₀ T B A),
        |stressRem d N x s T A| ≤ C_base * B * T ^ ((d : ℝ) - γ) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_u, hC_u, hu⟩ := stressOp_unit_scale_bound hd hs_pos hsd m_ord hc_sep (C_cov := C_cov) (C_sc := C_sc)
  obtain ⟨C_vol, _, hC_vol, _, hvc⟩ := ball_vol_and_pts_card_bounds hd hc_sep
  obtain ⟨C_cut, hC_cut, hcut⟩ := stressOp_cutoff_diff_bound hd hs_gt hsd hp_lo m_ord hc_sep (C_cov := C_cov) hC_sc 1 le_rfl
  obtain ⟨C_cstar, hC_cstar, hcstar⟩ := stressConst_abs_le hd hs_gt hsd hp_lo m_ord hc_sep (C_cov := C_cov) hC_sc
  let C_raw : ℝ := C_u + C_cut + C_cstar * ((d + 1 : ℕ) : ℝ) * C_vol
  let C_base : ℝ := C_raw * T_max ^ γ + 1
  refine ⟨C_base, by positivity, fun {N x} hcfg {x₀} hx₀ {T B} hT1 hTle hT3R {A} hA => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hT_pos : 0 < T := by linarith
  have hB : 0 ≤ B := hA.1
  have hA_norm : ∀ y : Amb d, ‖A y‖ ≤ B := fun y => by
    have h0 := hA.2.2.2.2 0 (Nat.zero_le _) y
    simpa [norm_iteratedFDeriv_zero] using h0
  have hop1 : |stressOp d N x s 1 A| ≤ C_u * B * T ^ d := hu hcfg hx₀ hT1 hA
  -- Part 2: `|stressOp T A - stressOp 1 A| ≤ C_cut * B * T ^ d`
  have hdiff : |stressOp d N x s T A - stressOp d N x s 1 A| ≤ C_cut * B * T ^ d := by
    have hbranch : (T ≤ (3 / 32 : ℝ) * R ∧ T ≤ T) ∨ (Part4bGeomOps.c_geom d / 4) * R ≤ T := by
      by_cases hT_sm : T ≤ (3 / 32 : ℝ) * R
      · exact Or.inl ⟨hT_sm, le_rfl⟩
      · push Not at hT_sm
        have hcg_le : Part4bGeomOps.c_geom d / 4 ≤ 3 / 32 := by
          unfold Part4bGeomOps.c_geom; linarith [c_ea'_le_one_eighth hd]
        exact Or.inr (by nlinarith)
    have hc := hcut hcfg hx₀ le_rfl hT1 hT3R hT1 (by linarith) hT1 hT3R hT1 hB hbranch
      hA.2.1 (fun y hy => hA.2.2.1 _ hy) hA.2.2.2.2
    simpa [Real.one_rpow, mul_one] using hc
  -- Part 3: Trace term `|stressConst * N * ∫ tr(A(R • z))| ≤ C_cstar * (d + 1) * C_vol * B * T ^ d`
  have htr : |stressConst d N x s * ((N : ℝ) * ∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d))| ≤
      C_cstar * ((d + 1 : ℕ) : ℝ) * C_vol * B * T ^ d := by
    let E₁ : Set (Amb d) := Metric.closedBall x₀ T
    let S₁ : Set (S d) := {z : S d | R • (z : Amb d) ∈ E₁}
    have hS₁_meas : MeasurableSet S₁ :=
      Metric.isClosed_closedBall.measurableSet.preimage (continuous_subtype_val.const_smul R).measurable
    have hint_ind : Integrable (S₁.indicator fun _ : S d => ((d + 1 : ℕ) : ℝ) * B) (sigma d) :=
      (integrable_const _).indicator hS₁_meas
    have htr_le : |∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d)| ≤
        ((d + 1 : ℕ) : ℝ) * B * (sigma d).real S₁ := by
      calc |∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d)|
          ≤ ∫ z : S d, |Part4bGeomOps.tensorTrace (A (R • (z : Amb d)))| ∂(sigma d) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : S d, S₁.indicator (fun _ => ((d + 1 : ℕ) : ℝ) * B) z ∂(sigma d) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hint_ind (Eventually.of_forall fun z => ?_)
            dsimp only
            by_cases hz : z ∈ S₁
            · rw [Set.indicator_of_mem hz]
              exact (Part4bGeomOps.tensorTrace_le_norm _).trans
                (mul_le_mul_of_nonneg_left (hA_norm _) (Nat.cast_nonneg _))
            · rw [Set.indicator_of_notMem hz]
              have hgt : T < ‖R • (z : Amb d) - x₀‖ := by
                simpa [S₁, E₁, Metric.mem_closedBall, dist_eq_norm, not_le] using hz
              rw [hA.2.2.1 _ hgt, Part4bGeomOps.tensorTrace_zero, abs_zero]
        _ = ((d + 1 : ℕ) : ℝ) * B * (sigma d).real S₁ := by
            rw [integral_indicator_const _ hS₁_meas, smul_eq_mul, mul_comm]
    have hvol := (hvc hcfg hx₀ hT1).1
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    calc |stressConst d N x s| * ((N : ℝ) * |∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d)|)
        ≤ C_cstar * ((N : ℝ) * (((d + 1 : ℕ) : ℝ) * B * (sigma d).real S₁)) :=
          mul_le_mul (hcstar hcfg) (mul_le_mul_of_nonneg_left htr_le (Nat.cast_nonneg N)) (by positivity) hC_cstar.le
      _ = C_cstar * ((d + 1 : ℕ) : ℝ) * B * ((N : ℝ) * (sigma d).real S₁) := by ring
      _ ≤ C_cstar * ((d + 1 : ℕ) : ℝ) * B * (C_vol * T ^ d) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = C_cstar * ((d + 1 : ℕ) : ℝ) * C_vol * B * T ^ d := by ring
  -- Combine Parts 1, 2, 3 and convert `T ^ d ≤ T_max ^ γ * T ^ (d - γ)`
  have hTd_le : T ^ d ≤ T_max ^ γ * T ^ ((d : ℝ) - γ) := by
    calc T ^ d = T ^ (d : ℝ) := (Real.rpow_natCast T d).symm
      _ = T ^ (γ + ((d : ℝ) - γ)) := by congr 1; ring
      _ = T ^ γ * T ^ ((d : ℝ) - γ) := Real.rpow_add hT_pos γ ((d : ℝ) - γ)
      _ ≤ T_max ^ γ * T ^ ((d : ℝ) - γ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT_pos.le hTle hγ_pos.le) (Real.rpow_nonneg hT_pos.le _)
  have hrem_abs : |stressRem d N x s T A| ≤ C_raw * B * T ^ d := by
    calc |stressRem d N x s T A|
        = |(stressOp d N x s T A - stressOp d N x s 1 A) + stressOp d N x s 1 A -
            stressConst d N x s * ((N : ℝ) * ∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d))| := by
          congr 1
          change stressOp d N x s T A - stressConst d N x s * ((N : ℝ) * ∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d)) = _
          ring
      _ ≤ |(stressOp d N x s T A - stressOp d N x s 1 A) + stressOp d N x s 1 A| +
            |stressConst d N x s * ((N : ℝ) * ∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d))| :=
          abs_sub _ _
      _ ≤ |stressOp d N x s T A - stressOp d N x s 1 A| + |stressOp d N x s 1 A| +
            |stressConst d N x s * ((N : ℝ) * ∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d))| := by
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ C_cut * B * T ^ d + C_u * B * T ^ d + C_cstar * ((d + 1 : ℕ) : ℝ) * C_vol * B * T ^ d := by
          exact add_le_add (add_le_add hdiff hop1) htr
      _ = C_raw * B * T ^ d := by dsimp only [C_raw]; ring
  calc |stressRem d N x s T A|
      ≤ C_raw * B * T ^ d := hrem_abs
    _ ≤ C_raw * B * (T_max ^ γ * T ^ ((d : ℝ) - γ)) := mul_le_mul_of_nonneg_left hTd_le (by positivity)
    _ = (C_raw * T_max ^ γ) * B * T ^ ((d : ℝ) - γ) := by ring
    _ ≤ C_base * B * T ^ ((d : ℝ) - γ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_base]; linarith) hB) (by positivity)

/-! ## Section 2: Multi-Scale Recursion and `(S8)` Stress-Tensor Bound -/

/-- POU decomposition step for an abstract `W`-scale difference tensor `ΔA` supported in `closedBall x₀ (4 * T)`. -/
private lemma stressRem_recursion_pou_step {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → S d} {s γ : ℝ} (hsd : s < (d : ℝ)) (m_ord : ℕ)
    {C_pou C_pk C_diff : ℝ} (hC_pou : 1 ≤ C_pou) (_hC_pk : 0 < C_pk) (hC_diff : 0 < C_diff)
    (hpou : ∀ (E : Set (S d)) (R r : ℝ), 0 < R → 0 < r → r ≤ 2 →
      ∃ (A : Finset (S d)) (ζ : S d → Amb d → ℝ),
        (∀ a ∈ A, a ∈ E) ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖) ∧
        (∀ a : S d, ContDiff ℝ ∞ (ζ a)) ∧
        (∀ (a : S d) (y : Amb d), 2 * (r * R) < ‖y - R • (a : Amb d)‖ → ζ a y = 0) ∧
        (∀ (a : S d) (y : Amb d), 0 ≤ ζ a y ∧ ζ a y ≤ 1) ∧
        (∀ y ∈ E, ∑ a ∈ A, ζ a (R • (y : Amb d)) = 1) ∧
        ∀ a ∈ A, ∀ j ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j (ζ a) y‖ ≤ C_pou * (r * R) ^ (-(j : ℝ)))
    (hpk : ∀ (z : S d) (r R' : ℝ) (A : Finset (S d)), 0 < r → r ≤ 2 → r ≤ R' →
      (∀ a ∈ A, ‖(a : Amb d) - (z : Amb d)‖ ≤ R') →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖(a : Amb d) - (b : Amb d)‖) →
      (A.card : ℝ) ≤ C_pk * (R' / r) ^ d)
    {x₀ : Amb d} (hx₀ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    {T W B M_rec : ℝ} (hW1 : 1 ≤ W) (h4WT : 4 * W ≤ T) (hT_3R : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hB : 0 ≤ B) (hM_nn : 0 ≤ M_rec)
    (ΔA : Amb d → (Amb d →L[ℝ] Amb d))
    (hΔ_cd : ContDiff ℝ (2 * m_ord : ℕ) ΔA)
    (hΔ_bd : ∀ j ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j ΔA y‖ ≤ C_diff * (B * (W / T)) * W ^ (-(j : ℝ)))
    (hΔ_supp : ∀ y : Amb d, 4 * T < ‖y - x₀‖ → ΔA y = 0)
    (hΔ_sym : ∀ y : Amb d, ‖y‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) → Part4bGeomOps.IsSymmTan ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) y (ΔA y))
    (hIH : ∀ (x₁ : Amb d) (B₁ : ℝ) (A₁ : Amb d → (Amb d →L[ℝ] Amb d)),
      ‖x₁‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
      IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₁ W B₁ A₁ →
      |stressRem d N x s W A₁| ≤ M_rec * B₁ * W ^ ((d : ℝ) - γ)) :
    let C_piece : ℝ := (2 ^ (2 * m_ord) : ℝ) * (C_pou * (2 ^ (2 * m_ord) : ℝ)) * C_diff
    let C_0 : ℝ := C_pk * (8 : ℝ) ^ d * C_piece
    |stressRem d N x s W ΔA| ≤ C_0 * (W / T) ^ (1 - γ) * M_rec * B * T ^ ((d : ℝ) - γ) := by
  intro C_piece C_0
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hT_pos : 0 < T := by linarith
  have hΔ_bd0 : ∀ y : Amb d, ‖ΔA y‖ ≤ C_diff * (B * (W / T)) := fun y => by
    have h0 := hΔ_bd 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
  let z₀ : Amb d := R⁻¹ • x₀
  have hz₀ : ‖z₀‖ = 1 := by
    dsimp only [z₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hx₀, inv_mul_cancel₀ hR_pos.ne']
  let E_pou : Set (S d) := {y : S d | ‖R • (y : Amb d) - x₀‖ ≤ 4 * T}
  let r_pou : ℝ := W / (2 * R)
  have hr_pos : 0 < r_pou := by positivity
  have hr_le2 : r_pou ≤ 2 := by
    dsimp only [r_pou]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hrR_eq : r_pou * R = W / 2 := by dsimp only [r_pou]; field_simp [hR_pos.ne']
  obtain ⟨A_net, ζ, hA_mem, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
    hpou E_pou R r_pou hR_pos hr_pos hr_le2
  have hcard : (A_net.card : ℝ) ≤ C_pk * (8 : ℝ) ^ d * (T / W) ^ d := by
    let z_S : S d := ⟨z₀, by simpa [S, Metric.mem_sphere, dist_zero_right] using hz₀⟩
    have hsub_ball : ∀ a ∈ A_net, ‖(a : Amb d) - (z_S : Amb d)‖ ≤ 4 * T / R := fun a ha => by
      have h1 : ‖R • (a : Amb d) - x₀‖ ≤ 4 * T := hA_mem a ha
      have h2 : R • (a : Amb d) - x₀ = R • ((a : Amb d) - (z_S : Amb d)) := by
        change R • (a : Amb d) - x₀ = R • ((a : Amb d) - R⁻¹ • x₀)
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at h1
      exact (le_div_iff₀ hR_pos).mpr (by linarith)
    have hpk_b := hpk z_S r_pou (4 * T / R) A_net hr_pos hr_le2
      (by dsimp only [r_pou]; rw [div_le_div_iff₀ (by positivity) hR_pos]; nlinarith) hsub_ball hA_sep
    refine hpk_b.trans_eq ?_
    have hrat : 4 * T / R / r_pou = 8 * (T / W) := by
      dsimp only [r_pou]; field_simp [hR_pos.ne', hW_pos.ne']; ring
    rw [hrat, mul_pow]; ring
  have hΔ_eq_sum : stressRem d N x s W ΔA =
      ∑ u ∈ A_net, stressRem d N x s W (fun y => ζ u y • ΔA y) := by
    have hcongr : stressRem d N x s W ΔA =
        stressRem d N x s W (fun y => ∑ u ∈ A_net, ζ u y • ΔA y) :=
      stressRem_congr_on_sphere (A₁ := ΔA) (A₂ := fun y => ∑ u ∈ A_net, ζ u y • ΔA y) fun y => by
        change ΔA (R • (y : Amb d)) = ∑ u ∈ A_net, ζ u (R • (y : Amb d)) • ΔA (R • (y : Amb d))
        by_cases hy : y ∈ E_pou
        · rw [← Finset.sum_smul, hζ_sum y hy, one_smul]
        · have hgt : 4 * T < ‖R • (y : Amb d) - x₀‖ := by simpa [E_pou, not_le] using hy
          have h0 : ΔA (R • (y : Amb d)) = 0 := hΔ_supp _ hgt
          rw [h0]; ext v; simp
    rw [hcongr]
    exact stressRem_finset_sum_bd hd hN hsd A_net (fun u y => ζ u y • ΔA y)
      (fun _ => C_pou * (C_diff * (B * (W / T)))) (fun _ _ => by positivity)
      (fun u _ => ((hζ_cd u).continuous.smul hΔ_cd.continuous).measurable)
      (fun u hu y => by
        rw [norm_smul, Real.norm_eq_abs]
        have hζ0 : |ζ u y| ≤ C_pou := by
          have h0 := hζ_bd u hu 0 (Nat.zero_le _) y
          simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
        exact mul_le_mul hζ0 (hΔ_bd0 y) (norm_nonneg _) (by positivity))
  have heach : ∀ u ∈ A_net,
      |stressRem d N x s W (fun y => ζ u y • ΔA y)| ≤ M_rec * (C_piece * B * (W / T)) * W ^ ((d : ℝ) - γ) := by
    intro u hu
    have hRu : ‖R • (u : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hζ_W : ∀ j ≤ 2 * m_ord, ∀ y : Amb d,
        ‖iteratedFDeriv ℝ j (ζ u) y‖ ≤ (C_pou * (2 ^ (2 * m_ord) : ℝ)) * W ^ (-(j : ℝ)) := fun j hj y => by
      have h1 := hζ_bd u hu j hj y; rw [hrR_eq] at h1
      have h2 : (W / 2) ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * W ^ (-(j : ℝ)) := by
        rw [Real.div_rpow hW_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ (2 * m_ord) : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
      rw [h2] at h1
      exact h1.trans (by
        calc C_pou * ((2 : ℝ) ^ (j : ℝ) * W ^ (-(j : ℝ)))
            = (C_pou * (2 : ℝ) ^ (j : ℝ)) * W ^ (-(j : ℝ)) := by ring
          _ ≤ (C_pou * (2 ^ (2 * m_ord) : ℝ)) * W ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2j (by linarith)) (by positivity))
    have htest : IsStressTest d R (2 * m_ord) (R • (u : Amb d)) W (C_piece * B * (W / T))
        (fun y => ζ u y • ΔA y) := by
      refine ⟨by positivity, ((hζ_cd u).of_le (WithTop.coe_le_coe.mpr le_top)).smul hΔ_cd,
        fun y hy => by
          dsimp only
          have h1 : 2 * (r_pou * R) < ‖y - R • (u : Amb d)‖ := by rw [hrR_eq]; linarith
          rw [hζ_supp u y h1]; ext v; simp,
        fun y hy => Part4bGeomOps.isSymmTan_smul _ (hΔ_sym y hy),
        fun j hj y => ?_⟩
      have hb := norm_iteratedFDeriv_smul_rescaled (f := ζ u) (g := ΔA) hW_pos (by positivity) (by positivity)
        ((hζ_cd u).of_le (WithTop.coe_le_coe.mpr le_top)) hΔ_cd hζ_W hΔ_bd hj y
      refine hb.trans_eq ?_; dsimp only [C_piece]; ring
    exact hIH (R • (u : Amb d)) (C_piece * B * (W / T)) (fun y => ζ u y • ΔA y) hRu htest
  have hpow2 : (T / W) ^ d * (W / T) * W ^ ((d : ℝ) - γ) = (W / T) ^ (1 - γ) * T ^ ((d : ℝ) - γ) := by
    rw [← Real.rpow_natCast (T / W) d, Real.div_rpow hT_pos.le hW_pos.le,
      Real.div_rpow hW_pos.le hT_pos.le]
    simp_rw [Real.rpow_sub hW_pos, Real.rpow_sub hT_pos, Real.rpow_one]
    have hTd : T ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    have hWd : W ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hW_pos _).ne'
    have hTg : T ^ γ ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    have hWg : W ^ γ ≠ 0 := (Real.rpow_pos_of_pos hW_pos _).ne'
    field_simp [hT_pos.ne', hW_pos.ne', hTd, hWd, hTg, hWg]
  rw [hΔ_eq_sum]
  calc |∑ u ∈ A_net, stressRem d N x s W (fun y => ζ u y • ΔA y)|
      ≤ ∑ u ∈ A_net, |stressRem d N x s W (fun y => ζ u y • ΔA y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ A_net, (M_rec * (C_piece * B * (W / T)) * W ^ ((d : ℝ) - γ)) := Finset.sum_le_sum heach
    _ = (A_net.card : ℝ) * (M_rec * (C_piece * B * (W / T)) * W ^ ((d : ℝ) - γ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_pk * (8 : ℝ) ^ d * (T / W) ^ d) * (M_rec * (C_piece * B * (W / T)) * W ^ ((d : ℝ) - γ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C_0 * M_rec * B * ((T / W) ^ d * (W / T) * W ^ ((d : ℝ) - γ)) := by dsimp only [C_0]; ring
    _ = C_0 * (W / T) ^ (1 - γ) * M_rec * B * T ^ ((d : ℝ) - γ) := by rw [hpow2]; ring

/-- One-step recursion inequality for `stressRem`: reducing scale `T` to scale `W = θ * T`
(`1 ≤ W`, `4 * W ≤ T`, `T ≤ c_geom d * R`). -/
private lemma stressRem_recursion_step {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ (C_0 C_1 : ℝ), 0 < C_0 ∧ 0 < C_1 ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T W B M_rec : ℝ} (_ : 1 ≤ W) (_ : 4 * W ≤ T)
        (_ : T ≤ Part4bGeomOps.c_geom d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (_ : 0 ≤ M_rec)
        {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₀ T B A)
        (_ : ∀ (x₁ : Amb d) (B₁ : ℝ) (A₁ : Amb d → (Amb d →L[ℝ] Amb d)),
          ‖x₁‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
          IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₁ W B₁ A₁ →
          |stressRem d N x s W A₁| ≤ M_rec * B₁ * W ^ ((d : ℝ) - γ)),
        |stressRem d N x s T A| ≤
          (C_1 * (W / T) ^ (-γ) + C_0 * (W / T) ^ (1 - γ) * M_rec) * B * T ^ ((d : ℝ) - γ) := by
  obtain ⟨_, _, hγ_lta⟩ := gamma_le_half_and_lt_aexp (d := d) (s := s) (p := p) hγ_pos hγ_hi
  obtain ⟨C_cut, hC_cut, hcut⟩ := stressOp_cutoff_diff_bound hd hs_gt hsd hp_lo m_ord hc_sep (C_cov := C_cov) hC_sc 1 le_rfl
  obtain ⟨C_avg, hC_avg, havg⟩ := stressRem_ballAvgOp_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_diff, hC_diff, hdiff⟩ := Part4bGeomOps.radExt_sub_ballAvgOp_deriv_bounds hd (2 * m_ord) (by omega)
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd (2 * m_ord)
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  let C_piece : ℝ := (2 ^ (2 * m_ord) : ℝ) * (C_pou * (2 ^ (2 * m_ord) : ℝ)) * C_diff
  let C_0 : ℝ := C_pk * (8 : ℝ) ^ d * C_piece
  let C_1 : ℝ := C_cut + C_avg
  refine ⟨C_0, C_1, by positivity, by positivity,
    fun {N x} hcfg {x₀} hx₀ {T W B M_rec} hW1 h4WT hTR hM_nn {A} hA hIH => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hB : 0 ≤ B := hA.1
  have hc_geom_le : Part4bGeomOps.c_geom d ≤ 1 / 64 := by
    unfold Part4bGeomOps.c_geom; linarith [c_ea'_le_one_eighth hd]
  have hT_3R : T ≤ 3 * R := by nlinarith
  have hT_332 : T ≤ (3 / 32 : ℝ) * R := by nlinarith
  -- Tangent frame `U₀` at `z₀ = R⁻¹ • x₀`
  let z₀ : Amb d := R⁻¹ • x₀
  have hz₀ : ‖z₀‖ = 1 := by
    dsimp only [z₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hx₀, inv_mul_cancel₀ hR_pos.ne']
  let U₀ : Ed d →ₗᵢ[ℝ] Amb d := Part4bGeomOps.unitTangentFrame d z₀
  have hU₀ : ∀ u, ⟪U₀ u, R⁻¹ • x₀⟫_ℝ = 0 := fun u => Part4bGeomOps.unitTangentFrame_ortho hz₀ u
  -- Decompose `A = radExt = ballAvgOp + ΔA` on `S_R^d`
  let A_rad : Amb d → (Amb d →L[ℝ] Amb d) := Part4bGeomOps.radExt R x₀ T A
  let A_avg : Amb d → (Amb d →L[ℝ] Amb d) := Part4bGeomOps.ballAvgOp d R x₀ U₀ T W A
  let ΔA : Amb d → (Amb d →L[ℝ] Amb d) := fun y => A_rad y - A_avg y
  have hΔ_info := hdiff hR_pos hx₀ hU₀ hW1 h4WT hTR hB hA.2.1 hA.2.2.2.1 hA.2.2.2.2
  have hΔ_supp := Part4bGeomOps.radExt_sub_ballAvgOp_supp (x0 := x₀) (U0 := U₀) (W := W) (A := A) hR_pos hT_pos
  have hA_norm : ∀ y : Amb d, ‖A y‖ ≤ B := fun y => by
    have h0 := hA.2.2.2.2 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
  obtain ⟨hrad_cont, hrad_bd⟩ := radExt_cont_and_norm_le hd hR_pos hx₀ hT_pos hTR hB hA.2.1.continuous hA_norm
  have hΔ_bd : ∀ y : Amb d, ‖ΔA y‖ ≤ C_diff * (B * (W / T)) := fun y => by
    have h0 := hΔ_info.2 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
  have havg_eq : A_avg = fun y => A_rad y - ΔA y := funext fun y => by dsimp only [ΔA]; abel
  have havg_meas : Measurable A_avg := by
    rw [havg_eq]; exact (hrad_cont.sub hΔ_info.1.continuous).measurable
  have havg_bd : ∀ y : Amb d, ‖A_avg y‖ ≤ B + C_diff * (B * (W / T)) := fun y => by
    rw [havg_eq]; exact (norm_sub_le _ _).trans (add_le_add (hrad_bd y) (hΔ_bd y))
  have hrem_split : stressRem d N x s T A =
      (stressOp d N x s T A - stressOp d N x s W A) +
      stressRem d N x s W A_avg + stressRem d N x s W ΔA := by
    have h1 := stressRem_sub_cutoff x s T W A
    have h2 : stressRem d N x s W A = stressRem d N x s W (fun y => A_avg y + ΔA y) :=
      stressRem_congr_on_sphere fun y => by
        have hyR : ‖R • (y : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y.2, mul_one]
        have hrad := Part4bGeomOps.radExt_eq_on_sphere hR_pos hT_pos hA.2.2.1 hyR
        dsimp only [ΔA, A_rad]; rw [← hrad]; abel
    rw [stressRem_add hd hcfg.hN hsd (by positivity) (by positivity) havg_meas hΔ_info.1.continuous.measurable
      havg_bd hΔ_bd] at h2
    linarith
  -- Exponent identity: `T ^ d * W ^ (-γ) = (W / T) ^ (-γ) * T ^ (d - γ)`
  have hpow1 : T ^ d * W ^ (-γ) = (W / T) ^ (-γ) * T ^ ((d : ℝ) - γ) := by
    calc T ^ d * W ^ (-γ)
        = T ^ (d : ℝ) * W ^ (-γ) := by rw [Real.rpow_natCast]
      _ = (T ^ γ * T ^ ((d : ℝ) - γ)) * W ^ (-γ) := by
          rw [← Real.rpow_add hT_pos, show γ + ((d : ℝ) - γ) = (d : ℝ) by ring]
      _ = (W ^ (-γ) * (T ^ (-γ))⁻¹) * T ^ ((d : ℝ) - γ) := by
          rw [← Real.rpow_neg hT_pos.le, neg_neg]; ring
      _ = (W / T) ^ (-γ) * T ^ ((d : ℝ) - γ) := by
          rw [Real.div_rpow hW_pos.le hT_pos.le, div_eq_mul_inv]
  -- Term 1: cutoff difference `|stressOp T A - stressOp W A| ≤ C_cut * (W / T) ^ (-γ) * B * T ^ (d - γ)`
  have hterm1 : |stressOp d N x s T A - stressOp d N x s W A| ≤
      C_cut * (W / T) ^ (-γ) * B * T ^ ((d : ℝ) - γ) := by
    have hc := hcut hcfg hx₀ hW1 (by linarith) hT_3R hT1 (by linarith) hT1 hT_3R (by linarith) hB
      (Or.inl ⟨hT_332, le_rfl⟩) hA.2.1 (fun y hy => hA.2.2.1 _ hy) hA.2.2.2.2
    have hWa_le : W ^ (-(2 * p - ((d : ℝ) - s))) ≤ W ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
    calc |stressOp d N x s T A - stressOp d N x s W A|
        ≤ C_cut * B * T ^ d * W ^ (-(2 * p - ((d : ℝ) - s))) := hc
      _ ≤ C_cut * B * T ^ d * W ^ (-γ) := mul_le_mul_of_nonneg_left hWa_le (by positivity)
      _ = C_cut * B * (T ^ d * W ^ (-γ)) := by ring
      _ = C_cut * (W / T) ^ (-γ) * B * T ^ ((d : ℝ) - γ) := by rw [hpow1]; ring
  -- Term 2: ball-averaged tensor `|stressRem W A_avg| ≤ C_avg * (W / T) ^ (-γ) * B * T ^ (d - γ)`
  have hterm2 : |stressRem d N x s W A_avg| ≤ C_avg * (W / T) ^ (-γ) * B * T ^ ((d : ℝ) - γ) := by
    have hb := havg hcfg hx₀ hU₀ hW1 h4WT hTR hA
    calc |stressRem d N x s W A_avg|
        ≤ C_avg * B * T ^ d * W ^ (-γ) := hb
      _ = C_avg * B * (T ^ d * W ^ (-γ)) := by ring
      _ = C_avg * (W / T) ^ (-γ) * B * T ^ ((d : ℝ) - γ) := by rw [hpow1]; ring
  -- Term 3: POU decomposition of `ΔA` at scale `W` + IH
  have hterm3 : |stressRem d N x s W ΔA| ≤ C_0 * (W / T) ^ (1 - γ) * M_rec * B * T ^ ((d : ℝ) - γ) :=
    stressRem_recursion_pou_step hd hcfg.hN hsd m_ord hC_pou hC_pk hC_diff hpou hpk hx₀ hW1 h4WT hT_3R hB hM_nn
      ΔA hΔ_info.1 hΔ_info.2 hΔ_supp.1 (fun y hy => hΔ_supp.2 y hy (hA.2.2.2.1 y hy)) hIH
  rw [hrem_split]
  have htri : |(stressOp d N x s T A - stressOp d N x s W A) + stressRem d N x s W A_avg + stressRem d N x s W ΔA| ≤
      |stressOp d N x s T A - stressOp d N x s W A| + |stressRem d N x s W A_avg| + |stressRem d N x s W ΔA| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  dsimp only [C_1]; linarith

/-- Small-to-geometric-scale recursion bound (`1 ≤ T ≤ c_geom d * R`). -/
private lemma stressRem_recursion_small_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ M_rec : ℝ, 0 < M_rec ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T B : ℝ} (_ : 1 ≤ T) (_ : T ≤ Part4bGeomOps.c_geom d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₀ T B A),
        |stressRem d N x s T A| ≤ M_rec * B * T ^ ((d : ℝ) - γ) := by
  obtain ⟨hγ_half, _, _⟩ := gamma_le_half_and_lt_aexp (d := d) (s := s) (p := p) hγ_pos hγ_hi
  obtain ⟨C_0, C_1, hC_0, hC_1, hstep⟩ :=
    stressRem_recursion_step hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  let K_0 : ℝ := max 1 C_0
  have hK0_ge : 1 ≤ K_0 := le_max_left _ _
  have hK0_pos : 0 < K_0 := by linarith
  let θ : ℝ := min (1 / 16 : ℝ) ((2 * K_0)⁻¹ ^ (2 : ℕ))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le16 : θ ≤ 1 / 16 := min_le_left _ _
  have hθ_le1 : θ ≤ 1 := hθ_le16.trans (by norm_num)
  have hθ_contract : C_0 * θ ^ (1 - γ) ≤ 1 / 2 := by
    have hθ_sq : θ ≤ (2 * K_0)⁻¹ ^ (2 : ℕ) := min_le_right _ _
    have hpow_le : θ ^ (1 - γ) ≤ θ ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_le1 (by linarith)
    have hsqrt_le : θ ^ ((1 : ℝ) / 2) ≤ (2 * K_0)⁻¹ := by
      have h1 := Real.rpow_le_rpow hθ_pos.le hθ_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    calc C_0 * θ ^ (1 - γ)
        ≤ K_0 * (2 * K_0)⁻¹ := mul_le_mul (le_max_right _ _) (hpow_le.trans hsqrt_le) (by positivity) hK0_pos.le
      _ = 1 / 2 := by field_simp [hK0_pos.ne']
  let T_base : ℝ := 1 / θ
  have hT_base_ge : 16 ≤ T_base := by
    dsimp only [T_base]; rw [le_div_iff₀ hθ_pos]; linarith
  obtain ⟨C_base, hC_base, hbase⟩ :=
    stressRem_small_scale_bound hd hs_gt hsd hp_lo hγ_pos m_ord hc_sep (C_cov := C_cov) hC_sc T_base (by linarith)
  let M_rec : ℝ := max C_base (2 * C_1 * θ ^ (-γ))
  have hM_pos : 0 < M_rec := lt_of_lt_of_le hC_base (le_max_left _ _)
  have hind : ∀ k : ℕ, ∀ {N : ℕ} {x : Fin N → S d}, SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x →
      ∀ {x₀ : Amb d}, ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
      ∀ {T B : ℝ}, 1 ≤ T → T ≤ Part4bGeomOps.c_geom d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
      T ≤ T_base ^ k →
      ∀ {A : Amb d → (Amb d →L[ℝ] Amb d)},
      IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₀ T B A →
      |stressRem d N x s T A| ≤ M_rec * B * T ^ ((d : ℝ) - γ) := by
    intro k
    induction k with
    | zero =>
      intro N x hcfg x₀ hx₀ T B hT1 hTR hT0 A hA
      have hT_le_base : T ≤ T_base := by rw [pow_zero] at hT0; linarith
      have hc_le : Part4bGeomOps.c_geom d ≤ 3 := by unfold Part4bGeomOps.c_geom; linarith [c_ea'_le_one_eighth hd]
      have hT3R : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by nlinarith [scaleR_pos (d := d) hcfg.hN]
      exact (hbase hcfg hx₀ hT1 hT_le_base hT3R hA).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA.1) (by positivity))
    | succ k ih =>
      intro N x hcfg x₀ hx₀ T B hT1 hTR hTk A hA
      by_cases hT_le : T ≤ T_base
      · have hc_le : Part4bGeomOps.c_geom d ≤ 3 := by unfold Part4bGeomOps.c_geom; linarith [c_ea'_le_one_eighth hd]
        have hT3R : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by nlinarith [scaleR_pos (d := d) hcfg.hN]
        exact (hbase hcfg hx₀ hT1 hT_le hT3R hA).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA.1) (by positivity))
      · push Not at hT_le
        let W : ℝ := θ * T
        have hT_pos : 0 < T := by linarith
        have hW1 : 1 ≤ W := by
          dsimp only [W, T_base] at hT_le ⊢
          have := (div_lt_iff₀ hθ_pos).mp hT_le; linarith
        have h4WT : 4 * W ≤ T := by dsimp only [W]; nlinarith
        have hWR : W ≤ Part4bGeomOps.c_geom d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
          dsimp only [W]; nlinarith [Part4bGeomOps.c_geom_pos d hd, scaleR_pos (d := d) hcfg.hN]
        have hWk : W ≤ T_base ^ k := by
          have h1 : θ * T ≤ θ * (T_base ^ (k + 1)) := mul_le_mul_of_nonneg_left hTk hθ_pos.le
          have h2 : θ * T_base ^ (k + 1) = T_base ^ k := by
            rw [pow_succ', ← mul_assoc]; dsimp only [T_base]; field_simp [hθ_pos.ne']
          linarith
        have hWT_eq : W / T = θ := by dsimp only [W]; field_simp [hT_pos.ne']
        have hst := hstep hcfg hx₀ hW1 h4WT hTR hM_pos.le hA (fun x₁ B₁ A₁ hx₁ hA₁ => ih hcfg hx₁ hW1 hWR hWk hA₁)
        rw [hWT_eq] at hst
        have hcoeff : C_1 * θ ^ (-γ) + C_0 * θ ^ (1 - γ) * M_rec ≤ M_rec := by
          have h1 : C_1 * θ ^ (-γ) ≤ (1 / 2 : ℝ) * M_rec := by
            have := le_max_right C_base (2 * C_1 * θ ^ (-γ)); linarith
          have h2 : C_0 * θ ^ (1 - γ) * M_rec ≤ (1 / 2 : ℝ) * M_rec :=
            mul_le_mul_of_nonneg_right hθ_contract hM_pos.le
          linarith
        exact hst.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hA.1) (by positivity))
  refine ⟨M_rec, hM_pos, fun {N x} hcfg {x₀} hx₀ {T B} hT1 hTR {A} hA => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < T⁻¹ by positivity)
    (show (T_base⁻¹ : ℝ) < 1 by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith))
  have hTk : T ≤ T_base ^ k := by
    rw [inv_pow] at hk
    have h1 := (inv_lt_inv₀ (pow_pos (by linarith : (0 : ℝ) < T_base) k) (by linarith)).mp hk
    exact h1.le
  exact hind k hcfg hx₀ hT1 hTR hTk hA

/-- All-scale bound on `stressRem d N x s T A` for any `1 ≤ T ≤ 3 * R`. -/
theorem stressRem_all_scale_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_all : ℝ, 0 < C_all ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T B : ℝ} (_ : 1 ≤ T) (_ : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₀ T B A),
        |stressRem d N x s T A| ≤ C_all * B * T ^ ((d : ℝ) - γ) := by
  obtain ⟨hγ_half, _, hγ_lta⟩ := gamma_le_half_and_lt_aexp (d := d) (s := s) (p := p) hγ_pos hγ_hi
  have hcg_pos : 0 < Part4bGeomOps.c_geom d := Part4bGeomOps.c_geom_pos d hd
  have hcg_le : Part4bGeomOps.c_geom d ≤ 1 / 64 := by
    unfold Part4bGeomOps.c_geom; linarith [c_ea'_le_one_eighth hd]
  let T_cap : ℝ := max 1 (6 / Part4bGeomOps.c_geom d)
  obtain ⟨M_rec, hM_rec, hrec⟩ :=
    stressRem_recursion_small_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_base, hC_base, hbase⟩ :=
    stressRem_small_scale_bound hd hs_gt hsd hp_lo hγ_pos m_ord hc_sep (C_cov := C_cov) hC_sc T_cap (le_max_left _ _)
  obtain ⟨C_cut, hC_cut, hcut⟩ :=
    stressOp_cutoff_diff_bound hd hs_gt hsd hp_lo m_ord hc_sep (C_cov := C_cov) hC_sc 1 le_rfl
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd (2 * m_ord)
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  let C_piece_g : ℝ := (2 ^ (2 * m_ord) : ℝ) * (C_pou * (2 ^ (2 * m_ord) : ℝ))
  let C_big : ℝ := C_cut * (6 / Part4bGeomOps.c_geom d) ^ γ +
    C_pk * (8 / Part4bGeomOps.c_geom d) ^ d * M_rec * C_piece_g
  let C_all : ℝ := max (max M_rec C_base) C_big
  refine ⟨C_all, by positivity, fun {N x} hcfg {x₀} hx₀ {T B} hT1 hT3R {A} hA => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hT_pos : 0 < T := by linarith
  have hB : 0 ≤ B := hA.1
  by_cases hT_sm : T ≤ Part4bGeomOps.c_geom d * R
  · exact (hrec hcfg hx₀ hT1 hT_sm hA).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hB) (by positivity))
  · push Not at hT_sm
    by_cases hR_sm : R < 2 / Part4bGeomOps.c_geom d
    · have hT_cap : T ≤ T_cap := by
        have h1 : 3 * R ≤ 6 / Part4bGeomOps.c_geom d := by
          have := mul_le_mul_of_nonneg_left hR_sm.le (by norm_num : (0 : ℝ) ≤ 3)
          linarith [show (3 : ℝ) * (2 / Part4bGeomOps.c_geom d) = 6 / Part4bGeomOps.c_geom d by ring]
        exact (hT3R.trans h1).trans (le_max_right _ _)
      exact (hbase hcfg hx₀ hT1 hT_cap hT3R hA).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) hB) (by positivity))
    · push Not at hR_sm
      let W₀ : ℝ := (Part4bGeomOps.c_geom d / 2) * R
      have hW0_ge1 : 1 ≤ W₀ := by
        dsimp only [W₀]
        have := (div_le_iff₀ hcg_pos).mp hR_sm; linarith
      have hW0_pos : 0 < W₀ := by linarith
      have hW0_le_cg : W₀ ≤ Part4bGeomOps.c_geom d * R := by dsimp only [W₀]; nlinarith
      have hW0_le_T : W₀ ≤ T := by dsimp only [W₀]; linarith
      -- Cutoff difference `|stressOp T A - stressOp W₀ A|`
      have hdiff : |stressOp d N x s T A - stressOp d N x s W₀ A| ≤
          C_cut * (6 / Part4bGeomOps.c_geom d) ^ γ * B * T ^ ((d : ℝ) - γ) := by
        have hbranch : (T ≤ (3 / 32 : ℝ) * R ∧ T ≤ T) ∨ (Part4bGeomOps.c_geom d / 4) * R ≤ T :=
          Or.inr (by nlinarith)
        have hc := hcut hcfg hx₀ hW0_ge1 hW0_le_T hT3R hT1 (by linarith) hT1 hT3R hW0_le_T hB
          hbranch hA.2.1 (fun y hy => hA.2.2.1 _ hy) hA.2.2.2.2
        have hWa : W₀ ^ (-(2 * p - ((d : ℝ) - s))) ≤ W₀ ^ (-γ) :=
          Real.rpow_le_rpow_of_exponent_le hW0_ge1 (by linarith)
        have hT_le_W0 : T ≤ (6 / Part4bGeomOps.c_geom d) * W₀ := by
          dsimp only [W₀]; field_simp [hcg_pos.ne']; linarith
        have hW0_pow : T ^ d * W₀ ^ (-γ) ≤ (6 / Part4bGeomOps.c_geom d) ^ γ * T ^ ((d : ℝ) - γ) := by
          have h1 : W₀ ^ (-γ) ≤ (6 / Part4bGeomOps.c_geom d) ^ γ * T ^ (-γ) := by
            have hle := Real.rpow_le_rpow hT_pos.le hT_le_W0 hγ_pos.le
            rw [Real.mul_rpow (by positivity) hW0_pos.le] at hle
            have h2 := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hW0_pos (-γ)).le
            have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hT_pos (-γ)).le
            rw [mul_assoc (W₀ ^ (-γ)), ← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero, mul_one] at h3
            have h4 : W₀ ^ (-γ) * ((6 / Part4bGeomOps.c_geom d) ^ γ * W₀ ^ γ) * T ^ (-γ) =
                (6 / Part4bGeomOps.c_geom d) ^ γ * T ^ (-γ) := by
              rw [show W₀ ^ (-γ) * ((6 / Part4bGeomOps.c_geom d) ^ γ * W₀ ^ γ) =
                (6 / Part4bGeomOps.c_geom d) ^ γ * (W₀ ^ (-γ) * W₀ ^ γ) by ring,
                ← Real.rpow_add hW0_pos, neg_add_cancel, Real.rpow_zero, mul_one]
            linarith
          calc T ^ d * W₀ ^ (-γ)
              ≤ T ^ d * ((6 / Part4bGeomOps.c_geom d) ^ γ * T ^ (-γ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (6 / Part4bGeomOps.c_geom d) ^ γ * (T ^ (d : ℝ) * T ^ (-γ)) := by rw [Real.rpow_natCast]; ring
            _ = (6 / Part4bGeomOps.c_geom d) ^ γ * T ^ ((d : ℝ) - γ) := by
                rw [← Real.rpow_add hT_pos, ← sub_eq_add_neg]
        calc |stressOp d N x s T A - stressOp d N x s W₀ A|
            ≤ C_cut * B * T ^ d * W₀ ^ (-(2 * p - ((d : ℝ) - s))) := hc
          _ ≤ C_cut * B * T ^ d * W₀ ^ (-γ) := mul_le_mul_of_nonneg_left hWa (by positivity)
          _ = C_cut * B * (T ^ d * W₀ ^ (-γ)) := by ring
          _ ≤ C_cut * B * ((6 / Part4bGeomOps.c_geom d) ^ γ * T ^ ((d : ℝ) - γ)) :=
              mul_le_mul_of_nonneg_left hW0_pow (by positivity)
          _ = C_cut * (6 / Part4bGeomOps.c_geom d) ^ γ * B * T ^ ((d : ℝ) - γ) := by ring
      -- POU on `S d` at radius `r₀ = c_geom d / 4` (so `2 * r₀ * R = W₀`)
      let r₀ : ℝ := Part4bGeomOps.c_geom d / 4
      have hr0_pos : 0 < r₀ := by positivity
      have hr0_le2 : r₀ ≤ 2 := by dsimp only [r₀]; linarith
      have hr0R : r₀ * R = W₀ / 2 := by dsimp only [r₀, W₀]; ring
      obtain ⟨A_net, ζ, _, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
        hpou Set.univ R r₀ hR_pos hr0_pos hr0_le2
      have hcard : (A_net.card : ℝ) ≤ C_pk * (8 / Part4bGeomOps.c_geom d) ^ d := by
        have hpk_b := hpk (northPole d) r₀ 2 A_net hr0_pos hr0_le2 hr0_le2
          (fun c _ => norm_sub_le_two_on_sphere c (northPole d)) hA_sep
        refine hpk_b.trans_eq ?_
        congr 2; dsimp only [r₀]; field_simp [hcg_pos.ne']; ring
      have hA_norm : ∀ y : Amb d, ‖A y‖ ≤ B := fun y => by
        have h0 := hA.2.2.2.2 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
      have hremW0_eq : stressRem d N x s W₀ A = ∑ u ∈ A_net, stressRem d N x s W₀ (fun y => ζ u y • A y) := by
        have hcg : stressRem d N x s W₀ A = stressRem d N x s W₀ (fun y => ∑ u ∈ A_net, ζ u y • A y) :=
          stressRem_congr_on_sphere fun y => by rw [← Finset.sum_smul, hζ_sum y (Set.mem_univ y), one_smul]
        rw [hcg]
        exact stressRem_finset_sum_bd hd hcfg.hN hsd A_net (fun u y => ζ u y • A y)
          (fun _ => C_pou * B) (fun _ _ => by positivity)
          (fun u _ => ((hζ_cd u).continuous.smul hA.2.1.continuous).measurable)
          (fun u hu y => by
            rw [norm_smul, Real.norm_eq_abs]
            have h0 := hζ_bd u hu 0 (Nat.zero_le _) y
            simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using mul_le_mul h0 (hA_norm y) (norm_nonneg _) (by positivity))
      have heach : ∀ u ∈ A_net,
          |stressRem d N x s W₀ (fun y => ζ u y • A y)| ≤ M_rec * (C_piece_g * B) * T ^ ((d : ℝ) - γ) := by
        intro u hu
        have hRu : ‖R • (u : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp u.2, mul_one]
        have hζ_W0 : ∀ j ≤ 2 * m_ord, ∀ y : Amb d,
            ‖iteratedFDeriv ℝ j (ζ u) y‖ ≤ (C_pou * (2 ^ (2 * m_ord) : ℝ)) * W₀ ^ (-(j : ℝ)) := fun j hj y => by
          have h1 := hζ_bd u hu j hj y; rw [hr0R] at h1
          have h2 : (W₀ / 2) ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * W₀ ^ (-(j : ℝ)) := by
            rw [Real.div_rpow hW0_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
          have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ (2 * m_ord) : ℝ) := by
            rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
          rw [h2] at h1
          exact h1.trans (by
            calc C_pou * ((2 : ℝ) ^ (j : ℝ) * W₀ ^ (-(j : ℝ)))
                = (C_pou * (2 : ℝ) ^ (j : ℝ)) * W₀ ^ (-(j : ℝ)) := by ring
              _ ≤ (C_pou * (2 ^ (2 * m_ord) : ℝ)) * W₀ ^ (-(j : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2j (by linarith)) (by positivity))
        have hA_W0 : ∀ j ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A y‖ ≤ B * W₀ ^ (-(j : ℝ)) := fun j hj y =>
          (hA.2.2.2.2 j hj y).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hW0_pos hW0_le_T (by simp)) hB)
        have htest : IsStressTest d R (2 * m_ord) (R • (u : Amb d)) W₀ (C_piece_g * B) (fun y => ζ u y • A y) := by
          refine ⟨by positivity, ((hζ_cd u).of_le (WithTop.coe_le_coe.mpr le_top)).smul hA.2.1,
            fun y hy => by
              dsimp only
              have h1 : 2 * (r₀ * R) < ‖y - R • (u : Amb d)‖ := by rw [hr0R]; linarith
              rw [hζ_supp u y h1]; ext v; simp,
            fun y hy => Part4bGeomOps.isSymmTan_smul _ (hA.2.2.2.1 y hy),
            fun j hj y => ?_⟩
          exact norm_iteratedFDeriv_smul_rescaled hW0_pos (by positivity) hB
            ((hζ_cd u).of_le (WithTop.coe_le_coe.mpr le_top)) hA.2.1 hζ_W0 hA_W0 hj y
        have hdγ_nn : 0 ≤ (d : ℝ) - γ := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        exact (hrec hcfg hRu hW0_ge1 hW0_le_cg htest).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hW0_pos.le hW0_le_T hdγ_nn) (by positivity))
      have hremW0_bd : |stressRem d N x s W₀ A| ≤
          C_pk * (8 / Part4bGeomOps.c_geom d) ^ d * M_rec * C_piece_g * B * T ^ ((d : ℝ) - γ) := by
        rw [hremW0_eq]
        calc |∑ u ∈ A_net, stressRem d N x s W₀ (fun y => ζ u y • A y)|
            ≤ ∑ u ∈ A_net, |stressRem d N x s W₀ (fun y => ζ u y • A y)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ A_net, (M_rec * (C_piece_g * B) * T ^ ((d : ℝ) - γ)) := Finset.sum_le_sum heach
          _ = (A_net.card : ℝ) * (M_rec * (C_piece_g * B) * T ^ ((d : ℝ) - γ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_pk * (8 / Part4bGeomOps.c_geom d) ^ d) * (M_rec * (C_piece_g * B) * T ^ ((d : ℝ) - γ)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
      have hsp := stressRem_sub_cutoff x s T W₀ A
      have hEq : stressRem d N x s T A = (stressOp d N x s T A - stressOp d N x s W₀ A) + stressRem d N x s W₀ A := by linarith
      rw [hEq]
      calc |(stressOp d N x s T A - stressOp d N x s W₀ A) + stressRem d N x s W₀ A|
          ≤ |stressOp d N x s T A - stressOp d N x s W₀ A| + |stressRem d N x s W₀ A| := abs_add_le _ _
        _ ≤ C_big * B * T ^ ((d : ℝ) - γ) := by dsimp only [C_big]; linarith
        _ ≤ C_all * B * T ^ ((d : ℝ) - γ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) (by positivity)

/-- `(S8)` Stress-tensor bound: for any `T`-scale smooth symmetric-tangent test tensor `A`
with zero integrated trace on `S_R^d`, `|stressOp d N x s T A| ≤ C_S8 * B * T ^ (d - γ)`. -/
theorem stress_tensor_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_S8 : ℝ, 0 < C_S8 ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T B : ℝ} (_ : 1 ≤ T) (_ : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : IsStressTest d ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (2 * m_ord) x₀ T B A)
        (_ : ∫ z : S d, Part4bGeomOps.tensorTrace (A ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (z : Amb d))) ∂(sigma d) = 0),
        |stressOp d N x s T A| ≤ C_S8 * B * T ^ ((d : ℝ) - γ) := by
  obtain ⟨C_all, hC_all, hall⟩ :=
    stressRem_all_scale_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  refine ⟨C_all, hC_all, fun {N x} hcfg {x₀} hx₀ {T B} hT1 hT3R {A} hA htr0 => ?_⟩
  have hb := hall hcfg hx₀ hT1 hT3R hA
  unfold stressRem at hb; dsimp only at hb
  rw [htr0, mul_zero, mul_zero, sub_zero] at hb
  exact hb

/-! ## Section 3: Master First-Variation Bound -/

/-- Kernel decomposition helper for `first_var_bound`: splits `nuDouble K_fv` into near stress,
near tangent linearization error, and far tail. -/
private lemma first_var_nuDouble_split {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → S d} {s T B M_A : ℝ} (hs_pos : 0 < s) (hsd : s < (d : ℝ))
    (hB : 0 ≤ B) (hMA : 0 ≤ M_A)
    (hx_inj : Function.Injective x)
    {v : Amb d → Amb d} (hv2 : ContDiff ℝ 2 v)
    (hv1_bd : ∀ y : Amb d, ‖fderiv ℝ v y‖ ≤ B)
    (hA_cont : Continuous (Part4bGeomOps.symTanDiff ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) v))
    (hA_norm : ∀ y : Amb d, ‖Part4bGeomOps.symTanDiff ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) v y‖ ≤ M_A) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let A_v : Amb d → (Amb d →L[ℝ] Amb d) := Part4bGeomOps.symTanDiff R v
    nuDouble d N x (fun a b => -s * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ) =
      (-s) * stressOp d N x s T A_v +
      ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b =>
        stressChi (‖a - b‖ / T) * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b) +
      nuDouble d N x (fun a b =>
        (1 - stressChi (‖a - b‖ / T)) * (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ) := by
  intro R A_v
  have hR_pos : 0 < R := scaleR_pos hN
  have hpt_univ : ∀ K : Amb d → Amb d → ℝ,
      ptsDoubleOn d N N N x x Set.univ Set.univ K = nuDouble d N x K := fun K =>
    ptsDoubleOn_univ_eq_nuDouble hx_inj K
  let K_fv : Amb d → Amb d → ℝ := fun a b => -s * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ
  let K_st : Amb d → Amb d → ℝ := fun a b => (-s) * stressKernel s T A_v a b
  let K_lin : Amb d → Amb d → ℝ := fun a b =>
    stressChi (‖a - b‖ / T) * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b
  let K_lin' : Amb d → Amb d → ℝ := fun a b =>
    stressChi (‖a - b‖ / T) * (-s) * ‖a - b‖ ^ (-s - 2) * (⟪v a - v b, a - b⟫_ℝ - ⟪A_v a (a - b), a - b⟫_ℝ)
  let K_far : Amb d → Amb d → ℝ := fun a b =>
    (1 - stressChi (‖a - b‖ / T)) * (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ
  have hK_eq_all : ∀ a b : Amb d, K_fv a b = (K_st a b + K_lin' a b) + K_far a b := fun a b => by
    dsimp only [K_fv, K_st, K_lin', K_far, stressKernel]; ring
  have hKlin_sphere : ∀ y₁ y₂ : S d,
      K_lin' (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) = K_lin (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := fun y₁ y₂ => by
    have h1 : ‖R • (y₁ : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]
    have h2 : ‖R • (y₂ : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₂.2, mul_one]
    have hlin_id := Part4bGeomOps.tanLinErrKernel_eq_on_sphere h1 h2 hR_pos hv2
    dsimp only [K_lin', K_lin, A_v]; rw [hlin_id]
  have hv1 : ContDiff ℝ 1 v := hv2.of_le (by norm_num)
  have hv_lip : ∀ a b : Amb d, ‖v a - v b‖ ≤ B * ‖a - b‖ := fun a b =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hv1.differentiable (by norm_num) y)
      (fun y _ => hv1_bd y) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  have hKst_int := integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
    (K := K_st) (M := s * M_A)
    ((measurable_const : Measurable (fun _ : Amb d × Amb d => -s)).mul (stressKernel_measurable s T hA_cont.measurable))
    (by positivity) fun a b => by
      dsimp only [K_st]; rw [abs_mul, abs_neg, abs_of_pos hs_pos]
      exact (mul_le_mul_of_nonneg_left (stressKernel_abs_le hMA hA_norm a b) hs_pos.le).trans_eq (by ring)
  have hKlin_int : (∀ a : S d, Integrable (fun b : S d => Set.univ.indicator (K_lin' (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) ∧
      (∀ b : S d, Integrable (fun a : S d => Set.univ.indicator (fun y => K_lin' y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) ∧
      Integrable (fun p : S d × S d =>
        Set.univ.indicator (fun a => Set.univ.indicator (K_lin' a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) := by
    have hKlin_meas : Measurable (Function.uncurry K_lin') := by
      have hchi_m : Measurable (fun p : Amb d × Amb d => stressChi (‖p.1 - p.2‖ / T)) :=
        stressChi_contDiff.continuous.measurable.comp ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.div_const T)
      refine ((hchi_m.mul measurable_const).mul ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s - 2))).mul ?_
      have h1_m : Measurable (fun p : Amb d × Amb d => ⟪v p.1 - v p.2, p.1 - p.2⟫_ℝ) :=
        (((hv2.continuous.comp continuous_fst).sub (hv2.continuous.comp continuous_snd)).inner
          (continuous_fst.sub continuous_snd)).measurable
      have h2_m : Measurable (fun p : Amb d × Amb d => ⟪A_v p.1 (p.1 - p.2), p.1 - p.2⟫_ℝ) :=
        continuous_inner.measurable.comp
          (((isBoundedBilinearMap_apply.continuous.measurable).comp
            ((hA_cont.measurable.comp measurable_fst).prodMk (continuous_fst.sub continuous_snd).measurable)).prodMk
            (continuous_fst.sub continuous_snd).measurable)
      exact h1_m.sub h2_m
    exact integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
      (M := s * (B + M_A)) hKlin_meas (by positivity) fun a b => by
        by_cases hab : a = b
        · subst hab; simp [K_lin']; positivity
        · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
          have hpow : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
            rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
          have hker_le : |⟪v a - v b, a - b⟫_ℝ - ⟪A_v a (a - b), a - b⟫_ℝ| ≤ (B + M_A) * ‖a - b‖ ^ 2 := by
            have h1 : |⟪v a - v b, a - b⟫_ℝ| ≤ B * ‖a - b‖ ^ 2 := by
              calc |⟪v a - v b, a - b⟫_ℝ|
                  ≤ ‖v a - v b‖ * ‖a - b‖ := abs_real_inner_le_norm _ _
                _ ≤ (B * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right (hv_lip a b) (norm_nonneg _)
                _ = B * ‖a - b‖ ^ 2 := by ring
            have h2 : |⟪A_v a (a - b), a - b⟫_ℝ| ≤ M_A * ‖a - b‖ ^ 2 := by
              calc |⟪A_v a (a - b), a - b⟫_ℝ|
                  ≤ ‖A_v a (a - b)‖ * ‖a - b‖ := abs_real_inner_le_norm _ _
                _ ≤ (‖A_v a‖ * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right ((A_v a).le_opNorm _) (norm_nonneg _)
                _ ≤ (M_A * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA_norm a) (norm_nonneg _)) (norm_nonneg _)
                _ = M_A * ‖a - b‖ ^ 2 := by ring
            exact (abs_sub _ _).trans (by linarith)
          dsimp only [K_lin']
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (stressChi_nonneg _), abs_neg, abs_of_pos hs_pos,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          calc stressChi (‖a - b‖ / T) * s * ‖a - b‖ ^ (-s - 2) * |⟪v a - v b, a - b⟫_ℝ - ⟪A_v a (a - b), a - b⟫_ℝ|
              ≤ 1 * s * ‖a - b‖ ^ (-s - 2) * ((B + M_A) * ‖a - b‖ ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (stressChi_le_one _) hs_pos.le)
                  (Real.rpow_nonneg (norm_nonneg _) _)) hker_le (abs_nonneg _) (by positivity)
            _ = s * (B + M_A) * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2) := by ring
            _ = s * (B + M_A) * ‖a - b‖ ^ (-s) := by rw [hpow]
  have hKfar_int : (∀ a : S d, Integrable (fun b : S d => Set.univ.indicator (K_far (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) ∧
      (∀ b : S d, Integrable (fun a : S d => Set.univ.indicator (fun y => K_far y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) ∧
      Integrable (fun p : S d × S d =>
        Set.univ.indicator (fun a => Set.univ.indicator (K_far a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) := by
    have hKfar_meas : Measurable (Function.uncurry K_far) :=
      (((measurable_const.sub (stressChi_contDiff.continuous.measurable.comp
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.div_const T))).mul measurable_const).mul
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s - 2))).mul
        (((hv2.continuous.comp continuous_fst).sub (hv2.continuous.comp continuous_snd)).inner
          (continuous_fst.sub continuous_snd)).measurable
    exact integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
      (M := s * B) hKfar_meas (by positivity) fun a b => by
        by_cases hab : a = b
        · subst hab; simp [K_far]; positivity
        · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
          have hpow : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
            rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
          have h1c : |1 - stressChi (‖a - b‖ / T)| ≤ 1 := by
            rw [abs_of_nonneg (by linarith [stressChi_le_one (‖a - b‖ / T)])]
            linarith [stressChi_nonneg (‖a - b‖ / T)]
          have hinn : |⟪v a - v b, a - b⟫_ℝ| ≤ B * ‖a - b‖ ^ 2 := by
            calc |⟪v a - v b, a - b⟫_ℝ|
                ≤ ‖v a - v b‖ * ‖a - b‖ := abs_real_inner_le_norm _ _
              _ ≤ (B * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right (hv_lip a b) (norm_nonneg _)
              _ = B * ‖a - b‖ ^ 2 := by ring
          dsimp only [K_far]
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hs_pos, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          calc |1 - stressChi (‖a - b‖ / T)| * s * ‖a - b‖ ^ (-s - 2) * |⟪v a - v b, a - b⟫_ℝ|
              ≤ 1 * s * ‖a - b‖ ^ (-s - 2) * (B * ‖a - b‖ ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1c hs_pos.le)
                  (Real.rpow_nonneg (norm_nonneg _) _)) hinn (abs_nonneg _) (by positivity)
            _ = s * B * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2) := by ring
            _ = s * B * ‖a - b‖ ^ (-s) := by rw [hpow]
  rw [← hpt_univ K_fv, ← hpt_univ K_far]
  have hcg : ptsDoubleOn d N N N x x Set.univ Set.univ K_fv =
      ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b => (K_st a b + K_lin' a b) + K_far a b) :=
    ptsDoubleOn_congr (fun _ _ _ _ _ => hK_eq_all _ _) hd
  have hcg_lin : ptsDoubleOn d N N N x x Set.univ Set.univ K_lin' =
      ptsDoubleOn d N N N x x Set.univ Set.univ K_lin :=
    ptsDoubleOn_congr (fun y₁ y₂ _ _ _ => hKlin_sphere y₁ y₂) hd
  rw [hcg]
  have hsum12_1 : ∀ i : Fin N, Integrable (fun b : S d => Set.univ.indicator (fun y => K_st (R • (x i : Amb d)) y + K_lin' (R • (x i : Amb d)) y) (R • (b : Amb d))) (sigma d) :=
    fun i => ((hKst_int.1 (x i)).add (hKlin_int.1 (x i))).congr (Eventually.of_forall fun _ => by simp only [Pi.add_apply, Set.indicator_univ]; rfl)
  have hsum12_2 : ∀ j : Fin N, Integrable (fun a : S d => Set.univ.indicator (fun y => K_st y (R • (x j : Amb d)) + K_lin' y (R • (x j : Amb d))) (R • (a : Amb d))) (sigma d) :=
    fun j => ((hKst_int.2.1 (x j)).add (hKlin_int.2.1 (x j))).congr (Eventually.of_forall fun _ => by simp only [Pi.add_apply, Set.indicator_univ]; rfl)
  have hsum12_p : Integrable (fun p : S d × S d => Set.univ.indicator (fun a => Set.univ.indicator (fun b => K_st a b + K_lin' a b) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
    (hKst_int.2.2.add hKlin_int.2.2).congr (Eventually.of_forall fun _ => by simp only [Pi.add_apply, Set.indicator_univ]; rfl)
  rw [ptsDoubleOn_add (K₁ := fun a b => K_st a b + K_lin' a b) (K₂ := K_far)
      hsum12_1 (fun i => hKfar_int.1 (x i)) hsum12_2 (fun j => hKfar_int.2.1 (x j)) hsum12_p hKfar_int.2.2,
    ptsDoubleOn_add (K₁ := K_st) (K₂ := K_lin')
      (fun i => hKst_int.1 (x i)) (fun i => hKlin_int.1 (x i))
      (fun j => hKst_int.2.1 (x j)) (fun j => hKlin_int.2.1 (x j)) hKst_int.2.2 hKlin_int.2.2,
    hcg_lin]
  congr 2
  rw [ptsDoubleOn_smul (-s) (stressKernel s T A_v), hpt_univ]; rfl

/-- `(§S10)` Master first-variation bound for smooth tangent vector fields on `S_R^d`. -/
theorem first_var_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (hγ_pos : 0 < γ)
    (hγ_hi : (2 * p - ((d : ℝ) - s) ≤ 1 → γ < (2 * p - ((d : ℝ) - s)) / 2) ∧
             (1 < 2 * p - ((d : ℝ) - s) → γ ≤ 1 / 2))
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_cov : 0 < C_cov) (hC_sc : 0 < C_sc) :
    ∃ (m_v : ℕ) (C_v : ℝ), 2 ≤ m_v ∧ 0 < C_v ∧
      ∀ (N : ℕ) (x : Fin N → S d),
        SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x →
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        ∀ (x₀ : Amb d) (T B : ℝ) (v : Amb d → Amb d),
          ‖x₀‖ = R → 1 ≤ T → T ≤ 3 * R → 0 ≤ B →
          ContDiff ℝ (m_v : ℕ) v →
          (∀ y : Amb d, T < ‖y - x₀‖ → v y = 0) →
          (∀ y : Amb d, ‖y‖ = R → ⟪v y, y⟫_ℝ = 0) →
          (∀ j ≤ m_v, ∀ y : Amb d, ‖iteratedFDeriv ℝ j v y‖ ≤ B * T ^ (1 - (j : ℝ))) →
          |nuDouble d N x (fun a b => -s * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ)| ≤
            C_v * B * T ^ ((d : ℝ) - γ) := by
  have _ := hC_cov
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨_, hγ_lt1, hγ_lta⟩ := gamma_le_half_and_lt_aexp (d := d) (s := s) (p := p) hγ_pos hγ_hi
  obtain ⟨C_S8, hC_S8, hS8⟩ :=
    stress_tensor_bound hd hs_gt hsd hp_lo hp_hi hγ_pos hγ_hi m_ord hm_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_sym, hC_sym, hsym⟩ := Part4bGeomOps.symTanDiff_contDiff_and_bounds (d := d) (2 * m_ord)
  obtain ⟨C_lin, hC_lin, hlin⟩ :=
    tanLinErr_double_bound hd hs_gt hsd hp_lo hγ_pos hγ_lt1 hγ_lta m_ord hc_sep (C_cov := C_cov) (C_sc := C_sc)
  obtain ⟨C_far, hC_far, hfar⟩ :=
    far_first_var_bound hd hs_gt hsd hp_lo hγ_pos hγ_hi m_ord (c_sep := c_sep) (C_cov := C_cov) hC_sc
  let m_v : ℕ := 2 * m_ord + 2
  let C_v : ℝ := s * C_S8 * C_sym + C_lin * (1 + C_sc * C_sc) + C_far + 1
  refine ⟨m_v, C_v, by dsimp only [m_v]; omega, by positivity,
    fun N x hcfg => ?_⟩
  intro R x₀ T B v hx₀ hT1 hT3R hB hv_cd hv_supp hv_tan hv_bd
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hT_pos : 0 < T := by linarith
  -- Define the 3 kernel pieces: near stress, near linearization error, far tail
  let A_v : Amb d → (Amb d →L[ℝ] Amb d) := Part4bGeomOps.symTanDiff R v
  let K_fv : Amb d → Amb d → ℝ := fun a b => -s * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ
  let K_st : Amb d → Amb d → ℝ := fun a b => (-s) * stressKernel s T A_v a b
  let K_lin : Amb d → Amb d → ℝ := fun a b =>
    stressChi (‖a - b‖ / T) * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b
  let K_far : Amb d → Amb d → ℝ := fun a b =>
    (1 - stressChi (‖a - b‖ / T)) * (-s) * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫_ℝ
  -- Verify `A_v` is an `IsStressTest` with amplitude `C_sym * B` and zero integrated trace
  have hv_cd_sym : ContDiff ℝ ((2 * m_ord + 1 : ℕ) : ℕ∞) v :=
    hv_cd.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show 2 * m_ord + 1 ≤ m_v by dsimp only [m_v]; omega)))
  have hsym_v := hsym hR_pos hx₀ hT1 hT3R hB hv_cd_sym
    (fun j hj y => hv_bd j (by dsimp only [m_v]; omega) y) hv_supp
  have hAv_test : IsStressTest d R (2 * m_ord) x₀ T (C_sym * B) A_v :=
    ⟨by positivity, hsym_v.1, hsym_v.2.1,
      fun y hy => Part4bGeomOps.symTanDiff_isSymmTan hy hR_pos v, hsym_v.2.2⟩
  have hAv_norm : ∀ y : Amb d, ‖A_v y‖ ≤ C_sym * B := fun y => by
    have h0 := hsym_v.2.2 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using h0
  have hv1 : ContDiff ℝ 1 v :=
    hv_cd.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show 1 ≤ m_v by dsimp only [m_v]; omega)))
  have hv2 : ContDiff ℝ 2 v :=
    hv_cd.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show 2 ≤ m_v by dsimp only [m_v]; omega)))
  have hAv_tr0 : ∫ z : S d, Part4bGeomOps.tensorTrace (A_v (R • (z : Amb d))) ∂(sigma d) = 0 := by
    have htan_S : ∀ z : S d, ⟪v (R • (z : Amb d)), (z : Amb d)⟫_ℝ = 0 := fun z => by
      have hzR : ‖R • (z : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
      have h1 := hv_tan (R • (z : Amb d)) hzR
      rw [real_inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left hR_pos.ne'
    have hpt : ∀ z : S d, Part4bGeomOps.tensorTrace (A_v (R • (z : Amb d))) =
        Part1bStereoAndDiv.sphereDiv R v (R • (z : Amb d)) := fun z => by
      have hzR : ‖R • (z : Amb d)‖ = R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp z.2, mul_one]
      exact Part4bGeomOps.tensorTrace_symTanDiff_eq_sphereDiv hzR hR_pos (hv1.differentiable (by norm_num) _)
    simp_rw [hpt]
    rw [integral_sigma, Part1bStereoAndDiv.sphere_div_integral_zero hR_pos hv1 htan_S, smul_zero]
  -- Split `nuDouble d N x K_fv = (-s) * stressOp T A_v + ptsDoubleOn univ univ K_lin + nuDouble K_far`
  have hv1_bd : ∀ y : Amb d, ‖fderiv ℝ v y‖ ≤ B := fun y => by
    have hb1 := hv_bd 1 (by dsimp only [m_v]; omega) y
    rw [norm_iteratedFDeriv_one, show (1 : ℝ) - ((1 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one] at hb1
    exact hb1
  have hnu_split : nuDouble d N x K_fv =
      (-s) * stressOp d N x s T A_v + ptsDoubleOn d N N N x x Set.univ Set.univ K_lin + nuDouble d N x K_far :=
    first_var_nuDouble_split hd hcfg.hN hs_pos hsd hB (by positivity) hcfg.hmin.1
      hv2 hv1_bd hsym_v.1.continuous hAv_norm
  -- Bound the 3 pieces!
  have hb_st : |(-s) * stressOp d N x s T A_v| ≤ (s * C_S8 * C_sym) * B * T ^ ((d : ℝ) - γ) := by
    rw [abs_mul, abs_neg, abs_of_pos hs_pos]
    exact (mul_le_mul_of_nonneg_left (hS8 hcfg hx₀ hT1 hT3R hAv_test hAv_tr0) hs_pos.le).trans_eq (by ring)
  have hb_lin : |ptsDoubleOn d N N N x x Set.univ Set.univ K_lin| ≤
      (C_lin * (1 + C_sc * C_sc)) * B * T ^ ((d : ℝ) - γ) :=
    hlin hcfg (hasClippedCount_univ hcfg) (hasClippedCount_univ hcfg) hx₀ hT1 hT3R hB hv_cd
      (fun y hy => hv_supp y (by linarith)) hv_bd
  have hb_far : |nuDouble d N x K_far| ≤ C_far * B * T ^ ((d : ℝ) - γ) :=
    hfar hcfg hx₀ hT1 hT3R hB
      (hv_cd.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast (show m_ord ≤ m_v by dsimp only [m_v]; omega))))
      hv_supp (fun j hj y => hv_bd j (by dsimp only [m_v]; omega) y)
  change |nuDouble d N x K_fv| ≤ _
  rw [hnu_split]
  calc |(-s) * stressOp d N x s T A_v + ptsDoubleOn d N N N x x Set.univ Set.univ K_lin + nuDouble d N x K_far|
      ≤ |(-s) * stressOp d N x s T A_v + ptsDoubleOn d N N N x x Set.univ Set.univ K_lin| + |nuDouble d N x K_far| :=
        abs_add_le _ _
    _ ≤ |(-s) * stressOp d N x s T A_v| + |ptsDoubleOn d N N N x x Set.univ Set.univ K_lin| + |nuDouble d N x K_far| := by
        exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (s * C_S8 * C_sym) * B * T ^ ((d : ℝ) - γ) + (C_lin * (1 + C_sc * C_sc)) * B * T ^ ((d : ℝ) - γ) +
          C_far * B * T ^ ((d : ℝ) - γ) := by
        exact add_le_add (add_le_add hb_st hb_lin) hb_far
    _ = (s * C_S8 * C_sym + C_lin * (1 + C_sc * C_sc) + C_far) * B * T ^ ((d : ℝ) - γ) := by ring
    _ ≤ C_v * B * T ^ ((d : ℝ) - γ) := by
        dsimp only [C_v]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB) (Real.rpow_nonneg hT_pos.le _)

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion
