import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedAux
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellBounds
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellBiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellCross
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bShellThin
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bFarTail

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

/-! ## Section 1: Equal-Area Ball Potential Cap Bound and Minimizer Comparison Identity -/

/-- Upper bound on the background potential `Q_D(a) = N ∫_D ‖R•a - b‖^(-s) dσ` for `R•a ∈ D ⊆ eaBall W`. -/
lemma eaBall_riesz_pot_bound {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {s : ℝ} (hsd : s < (d : ℝ))
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    {D : Set (Amb d)} (hD_sub : D ⊆ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)
    (hD_meas : MeasurableSet D) {a : S d} (ha : ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (a : Amb d) ∈ D) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    (N : ℝ) * ∫ y : S d, D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d) ≤
      (((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ * (4 : ℝ) ^ ((d : ℝ) - s)) * W ^ ((d : ℝ) - s) := by
  intro R
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have h4WR_le2 : 4 * W / R ≤ 2 := by rw [div_le_iff₀ hR_pos]; nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hD_2W : ∀ y : S d, R • (y : Amb d) ∈ D → ‖R • (y : Amb d) - R • z‖ ≤ 2 * W := fun y hy => by
    have h1 := hD_sub hy; rw [eaBall_eq_ellipsoidCut_zero] at h1
    exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_le_cea 0 Fin.elim0 h1
  set capS : Set (S d) := {y : S d | ‖(y : Amb d) - (a : Amb d)‖ ≤ 4 * W / R}
  have hcap_meas : MeasurableSet capS :=
    (isClosed_le (continuous_norm.comp (continuous_subtype_val.sub continuous_const)) continuous_const).measurableSet
  have hr_int := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ hD_meas
    (K := fun x y => ‖x - y‖ ^ (-s))
    ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
    zero_le_one (fun x y => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])).1 a
  have hcap_int : Integrable (capS.indicator (fun y : S d => R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s))) (sigma d) :=
    (((integral_riesz_sigma hd hsd a).1.const_mul (R ^ (-s))).indicator hcap_meas)
  have hpt_le : ∀ y : S d, D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)) ≤
      capS.indicator (fun y' : S d => R ^ (-s) * ‖(y' : Amb d) - (a : Amb d)‖ ^ (-s)) y := by
    intro y
    by_cases hy : R • (y : Amb d) ∈ D
    · have hdist : ‖R • (y : Amb d) - R • (a : Amb d)‖ ≤ 4 * W := by
        have htri := norm_sub_le (R • (y : Amb d) - R • z) (R • (a : Amb d) - R • z)
        have hsub : R • (y : Amb d) - R • z - (R • (a : Amb d) - R • z) =
            R • (y : Amb d) - R • (a : Amb d) := by abel
        rw [hsub] at htri; linarith [hD_2W y hy, hD_2W a ha]
      have hy_cap : y ∈ capS := by
        change ‖(y : Amb d) - (a : Amb d)‖ ≤ 4 * W / R
        rw [le_div_iff₀ hR_pos, ← abs_of_pos hR_pos, ← Real.norm_eq_abs, mul_comm, ← norm_smul, smul_sub]
        exact hdist
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy_cap, norm_sub_rev (R • (a : Amb d)),
        ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
        Real.mul_rpow hR_pos.le (norm_nonneg _)]
    · rw [Set.indicator_of_notMem hy]
      exact Set.indicator_nonneg (fun _ _ => by positivity) y
  have hint_le : ∫ y : S d, D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d) ≤
      R ^ (-s) * ∫ y in capS, ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) ∂(sigma d) := by
    refine (integral_mono hr_int hcap_int hpt_le).trans_eq ?_
    rw [integral_indicator hcap_meas, integral_const_mul]
  have hcap_bd := integral_riesz_cap_le hd hsd a (by positivity : 0 ≤ 4 * W / R) h4WR_le2
  have hNR_cancel : (N : ℝ) * R ^ (-s) * R ^ (-((d : ℝ) - s)) = 1 := by
    have hRd : R ^ (d : ℝ) = (N : ℝ) := by rw [Real.rpow_natCast]; exact scaleR_pow_d (by omega) hN
    rw [← hRd, mul_assoc, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
    have : (d : ℝ) + (-s + -((d : ℝ) - s)) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hdiv_rpow : (4 * W / R) ^ ((d : ℝ) - s) = (4 : ℝ) ^ ((d : ℝ) - s) * W ^ ((d : ℝ) - s) * R ^ (-((d : ℝ) - s)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hR_pos.le),
      Real.mul_rpow (by norm_num) hW_pos.le, Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le]
  calc (N : ℝ) * ∫ y : S d, D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d)
      ≤ (N : ℝ) * (R ^ (-s) * ∫ y in capS, ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) ∂(sigma d)) :=
        mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * (R ^ (-s) * (((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ * (4 * W / R) ^ ((d : ℝ) - s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap_bd (by positivity)) (Nat.cast_nonneg N)
    _ = (((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ * (4 : ℝ) ^ ((d : ℝ) - s)) * W ^ ((d : ℝ) - s) *
        ((N : ℝ) * R ^ (-s) * R ^ (-((d : ℝ) - s))) := by rw [hdiv_rpow]; ring
    _ = (((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ * (4 : ℝ) ^ ((d : ℝ) - s)) * W ^ ((d : ℝ) - s) := by
        rw [hNR_cancel, mul_one]

private lemma localEnergy_add_two_ptsEvalOn_eq {d N m : ℕ} {s : ℝ}
    {D : Set (Amb d)} {pts : Fin m → S d} (hinj : Function.Injective pts)
    (hmem : ∀ i : Fin m, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) ∈ D)
    (P_ext0 : Amb d → ℝ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    localEnergy d N m pts D s + 2 * ptsEvalOn d N m pts D P_ext0 =
      (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) -
      2 * (∑ i : Fin m, (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d)) +
      2 * (∑ i : Fin m, P_ext0 (R • (pts i : Amb d))) +
      ((N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
        D.indicator (fun a => D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))
          ∂(sigma d) ∂(sigma d) -
        2 * (N : ℝ) * ∫ w : S d, D.indicator P_ext0 (R • (w : Amb d)) ∂(sigma d)) := by
  intro R
  have hsymm : ∀ a : Amb d, (∫ w : S d, D.indicator (fun b => ‖b - a‖ ^ (-s)) (R • (w : Amb d)) ∂(sigma d)) =
      ∫ w : S d, D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (w : Amb d)) ∂(sigma d) := fun a =>
    integral_congr_ae (Eventually.of_forall fun w => by
      dsimp only
      by_cases hw : R • (w : Amb d) ∈ D
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, norm_sub_rev]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw])
  have h1 : (∑ i : Fin m, ∑ j : Fin m, if pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ D ∧ R • (pts j : Amb d) ∈ D
        then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hne : pts i ≠ pts j ↔ i ≠ j := ⟨fun h e => h (congr_arg pts e), fun h e => h (hinj e)⟩
    have hmi : R • (pts i : Amb d) ∈ D := hmem i
    have hmj : R • (pts j : Amb d) ∈ D := hmem j
    by_cases hij : i = j <;> simp [hij, hne, hmi, hmj]
  have h2 : (N : ℝ) * ∑ i : Fin m, D.indicator (fun a => ∫ w : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d)) (R • (pts i : Amb d)) =
      ∑ i : Fin m, (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [Set.indicator_of_mem (hmem i)]
  have h2' : (N : ℝ) * ∑ j : Fin m, D.indicator (fun b => ∫ w : S d, D.indicator (fun a => ‖a - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d)) (R • (pts j : Amb d)) =
      ∑ i : Fin m, (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
      rw [Set.indicator_of_mem (hmem j), hsymm]
  have h3 : (∑ i : Fin m, D.indicator P_ext0 (R • (pts i : Amb d))) = ∑ i : Fin m, P_ext0 (R • (pts i : Amb d)) :=
    Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem i) _
  unfold localEnergy ptsDoubleOn ptsEvalOn; dsimp only
  rw [h1, h2, h2', h3]; ring

private lemma localEnergy_add_two_ptsEvalOn_filter_eq {d N m : ℕ} {s : ℝ}
    {D : Set (Amb d)} {pts : Fin m → S d} (hinj : Function.Injective pts)
    (P_ext0 : Amb d → ℝ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let I_in : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => R • (pts i : Amb d) ∈ D)
    localEnergy d N m pts D s + 2 * ptsEvalOn d N m pts D P_ext0 =
      (∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s)) -
      2 * (∑ i ∈ I_in, (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d)) +
      2 * (∑ i ∈ I_in, P_ext0 (R • (pts i : Amb d))) +
      ((N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
        D.indicator (fun a => D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))
          ∂(sigma d) ∂(sigma d) -
        2 * (N : ℝ) * ∫ w : S d, D.indicator P_ext0 (R • (w : Amb d)) ∂(sigma d)) := by
  intro R I_in
  have hsymm : ∀ a : Amb d, (∫ w : S d, D.indicator (fun b => ‖b - a‖ ^ (-s)) (R • (w : Amb d)) ∂(sigma d)) =
      ∫ w : S d, D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (w : Amb d)) ∂(sigma d) := fun a =>
    integral_congr_ae (Eventually.of_forall fun w => by
      dsimp only
      by_cases hw : R • (w : Amb d) ∈ D
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, norm_sub_rev]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw])
  have h1 : (∑ i : Fin m, ∑ j : Fin m, if pts i ≠ pts j ∧ R • (pts i : Amb d) ∈ D ∧ R • (pts j : Amb d) ∈ D
        then ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) else 0) =
      ∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then (0 : ℝ) else ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖ ^ (-s) := by
    dsimp only [I_in]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R • (pts i : Amb d) ∈ D
    · simp only [hi, ite_true, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (pts j : Amb d) ∈ D
      · have hne : pts i ≠ pts j ↔ i ≠ j := ⟨fun h e => h (congr_arg pts e), fun h e => h (hinj e)⟩
        by_cases hij : i = j <;> simp [hj, hij, hne]
      · simp [hj]
    · simp only [hi, ite_false, false_and, and_false, Finset.sum_const_zero]
  have h2 : (N : ℝ) * ∑ i : Fin m, D.indicator (fun a => ∫ w : S d, D.indicator (fun b => ‖a - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d)) (R • (pts i : Amb d)) =
      ∑ i ∈ I_in, (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d) := by
    rw [Finset.mul_sum]; dsimp only [I_in]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R • (pts i : Amb d) ∈ D <;> simp [hi]
  have h2' : (N : ℝ) * ∑ j : Fin m, D.indicator (fun b => ∫ w : S d, D.indicator (fun a => ‖a - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d)) (R • (pts j : Amb d)) =
      ∑ i ∈ I_in, (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d) := by
    rw [Finset.mul_sum]; dsimp only [I_in]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : R • (pts j : Amb d) ∈ D
    · simp only [hj, ite_true, Set.indicator_of_mem hj, hsymm]
    · simp [hj]
  have h3 : (∑ i : Fin m, D.indicator P_ext0 (R • (pts i : Amb d))) = ∑ i ∈ I_in, P_ext0 (R • (pts i : Amb d)) := by
    dsimp only [I_in]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R • (pts i : Amb d) ∈ D <;> simp [hi]
  unfold localEnergy ptsDoubleOn ptsEvalOn; dsimp only
  rw [h1, h2, h2', h3]; ring

/-- Exact minimizer comparison identity for replacing the inside points `I_in` of `x` in `D`
by any injective `m`-point configuration `pts'` inside `D` (where `m = I_in.card`). -/
lemma minimizer_local_comparison {d N m_ord : ℕ} (hd : 2 ≤ d)
    {s p c_sep C_cov C_sc : ℝ} (_hs_pos : 0 < s) (hsd : s < (d : ℝ))
    {x : Fin N → S d} (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let D : Set (Amb d) := eaBall d z U R W
    let I_in : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)
    let P_ext0 : Amb d → ℝ := fun a =>
      ptsEvalOn d N N x Dᶜ (fun b => stressChi (‖a - b‖ / (2 : ℝ) ^ (dyadicN W)) * ‖a - b‖ ^ (-s)) +
      (farTailPot N x s W a - farTailPot N x s W (R • z))
    ∀ (pts' : Fin I_in.card → S d),
      Function.Injective pts' →
      (∀ k : Fin I_in.card, R • (pts' k : Amb d) ∈ D) →
      localEnergy d N N x D s + 2 * ptsEvalOn d N N x D P_ext0 ≤
        localEnergy d N I_in.card pts' D s + 2 * ptsEvalOn d N I_in.card pts' D P_ext0 := by
  intro R D I_in P_ext0 pts' hinj' hmem'
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hD_meas : MeasurableSet D := by
    change MeasurableSet (eaBall d z U R W)
    rw [eaBall_eq_ellipsoidCut_zero]
    exact measurableSet_ellipsoidCut hd hz hUz hR_pos hW_le_cea 0 Fin.elim0
  have hD_2W : ∀ a ∈ D, ‖a - R • z‖ ≤ 2 * W := fun a ha => by
    change a ∈ eaBall d z U R W at ha; rw [eaBall_eq_ellipsoidCut_zero] at ha
    exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_le_cea 0 Fin.elim0 ha
  -- Build full `N`-point competitor `y` replacing `x` on `I_in` by `pts'`
  let y : Fin N → S d := fun i => if hi : i ∈ I_in then pts' (I_in.equivFin ⟨i, hi⟩) else x i
  have hy_inj : Function.Injective y := by
    intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ I_in <;> by_cases h2 : i₂ ∈ I_in
    · simp only [y, h1, h2, dite_true] at heq
      have hsub := I_in.equivFin.injective (hinj' heq)
      exact congr_arg Subtype.val hsub
    · simp only [y, h1, h2, dite_true, dite_false] at heq
      have hm1 : R • (y i₁ : Amb d) ∈ D := by simp only [y, h1, dite_true]; exact hmem' _
      have hm2 : R • (x i₂ : Amb d) ∉ D := fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [y, h1, dite_true] at hm1; rw [heq] at hm1; exact False.elim (hm2 hm1)
    · simp only [y, h1, h2, dite_true, dite_false] at heq
      have hm1 : R • (x i₁ : Amb d) ∉ D := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hm2 : R • (pts' (I_in.equivFin ⟨i₂, h2⟩) : Amb d) ∈ D := hmem' _
      rw [← heq] at hm2; exact False.elim (hm1 hm2)
    · simp only [y, h1, h2, dite_false] at heq
      exact hcfg.hmin.1 heq
  -- Rescaled minimality `∑_{i ≠ j} kR (x i) (x j) ≤ ∑_{i ≠ j} kR (y i) (y j)`
  let kR : S d → S d → ℝ := fun a b => ‖R • (a : Amb d) - R • (b : Amb d)‖ ^ (-s)
  have hmin_rescaled : (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else kR (x i) (x j)) ≤
      ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else kR (y i) (y j) := by
    have hmul := mul_le_mul_of_nonneg_left (hcfg.hmin.2 y hy_inj) (by positivity : 0 ≤ R ^ (-s))
    have hrw : ∀ f : Fin N → S d, R ^ (-s) * (∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else ‖(f i : Amb d) - (f j : Amb d)‖ ^ (-s)) =
        ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else kR (f i) (f j) := fun f => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · ring
      · dsimp only [kR]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
          Real.mul_rpow hR_pos.le (norm_nonneg _)]
    rwa [hrw x, hrw y] at hmul
  -- Split double sum into `I_in × I_in`, `2 * (I_in × I_out)`, `I_out × I_out`
  set I_out : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∉ D)
  have hsplit_sum : ∀ f : Fin N → S d,
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else kR (f i) (f j)) =
      (∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then (0 : ℝ) else kR (f i) (f j)) +
      2 * (∑ i ∈ I_in, ∑ j ∈ I_out, kR (f i) (f j)) +
      (∑ i ∈ I_out, ∑ j ∈ I_out, if i = j then (0 : ℝ) else kR (f i) (f j)) := by
    intro f
    have hdisj_I : Disjoint I_in I_out := Finset.disjoint_filter.mpr fun i _ h1 h2 => h2 h1
    have hunion_I : I_in ∪ I_out = Finset.univ := by
      ext i; simp only [I_in, I_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have h1 : ∀ g : Fin N → ℝ, ∑ i : Fin N, g i = (∑ i ∈ I_in, g i) + ∑ i ∈ I_out, g i := fun g => by
      rw [← Finset.sum_union hdisj_I, hunion_I]
    have hcross_ne : ∀ i ∈ I_in, ∀ j ∈ I_out, i ≠ j := fun i hi j hj heq =>
      Finset.disjoint_left.mp hdisj_I hi (heq ▸ hj)
    have hsym_cross : (∑ i ∈ I_out, ∑ j ∈ I_in, if i = j then (0 : ℝ) else kR (f i) (f j)) =
        ∑ i ∈ I_in, ∑ j ∈ I_out, kR (f i) (f j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      simp only [(hcross_ne i hi j hj).symm, ite_false, kR, norm_sub_rev]
    have hcross_simp : (∑ i ∈ I_in, ∑ j ∈ I_out, if i = j then (0 : ℝ) else kR (f i) (f j)) =
        ∑ i ∈ I_in, ∑ j ∈ I_out, kR (f i) (f j) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        simp only [hcross_ne i hi j hj, ite_false]
    calc (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else kR (f i) (f j))
        = (∑ i ∈ I_in, ∑ j : Fin N, if i = j then (0 : ℝ) else kR (f i) (f j)) +
          (∑ i ∈ I_out, ∑ j : Fin N, if i = j then (0 : ℝ) else kR (f i) (f j)) := h1 _
      _ = ((∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then (0 : ℝ) else kR (f i) (f j)) +
            (∑ i ∈ I_in, ∑ j ∈ I_out, if i = j then (0 : ℝ) else kR (f i) (f j))) +
          ((∑ i ∈ I_out, ∑ j ∈ I_in, if i = j then (0 : ℝ) else kR (f i) (f j)) +
            (∑ i ∈ I_out, ∑ j ∈ I_out, if i = j then (0 : ℝ) else kR (f i) (f j))) := by
          simp_rw [h1, Finset.sum_add_distrib]
      _ = _ := by rw [hcross_simp, hsym_cross]; ring
  have hout_eq : (∑ i ∈ I_out, ∑ j ∈ I_out, if i = j then (0 : ℝ) else kR (y i) (y j)) =
      ∑ i ∈ I_out, ∑ j ∈ I_out, if i = j then (0 : ℝ) else kR (x i) (x j) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' : i ∉ I_in := fun h => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp h).2
    have hj' : j ∉ I_in := fun h => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).2
    simp only [y, hi', hj', dite_false]
  have hy_in_sum : (∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then (0 : ℝ) else kR (y i) (y j)) =
      ∑ k₁ : Fin I_in.card, ∑ k₂ : Fin I_in.card, if k₁ = k₂ then (0 : ℝ) else kR (pts' k₁) (pts' k₂) := by
    rw [← Finset.sum_coe_sort I_in]
    refine Fintype.sum_equiv I_in.equivFin _ _ fun i₁ => ?_
    rw [← Finset.sum_coe_sort I_in]
    refine Fintype.sum_equiv I_in.equivFin _ _ fun i₂ => ?_
    have heq_iff : i₁.1 = i₂.1 ↔ I_in.equivFin i₁ = I_in.equivFin i₂ :=
      ⟨fun h => congr_arg I_in.equivFin (Subtype.ext h), fun h => congr_arg Subtype.val (I_in.equivFin.injective h)⟩
    simp only [y, i₁.2, i₂.2, dite_true, heq_iff]
  have hy_cross_sum : (∑ i ∈ I_in, ∑ j ∈ I_out, kR (y i) (y j)) =
      ∑ k : Fin I_in.card, ∑ j ∈ I_out, kR (pts' k) (x j) := by
    rw [← Finset.sum_coe_sort I_in]
    refine Fintype.sum_equiv I_in.equivFin _ _ fun i => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∉ I_in := fun h => (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).2
    simp only [y, i.2, hj', dite_true, dite_false]
  have hraw_ineq : (∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then (0 : ℝ) else kR (x i) (x j)) +
        2 * (∑ i ∈ I_in, ∑ j ∈ I_out, kR (x i) (x j)) ≤
      (∑ k₁ : Fin I_in.card, ∑ k₂ : Fin I_in.card, if k₁ = k₂ then (0 : ℝ) else kR (pts' k₁) (pts' k₂)) +
        2 * (∑ k : Fin I_in.card, ∑ j ∈ I_out, kR (pts' k) (x j)) := by
    rw [hsplit_sum x, hsplit_sum y, hout_eq, hy_in_sum, hy_cross_sum] at hmin_rescaled
    linarith
  -- Key pointwise identity for any `a : S d` with `R • a ∈ D`:
  -- `P_ext0 (R • a) - Q_D(a) = (∑ j ∈ I_out, kR a (x j)) - C_const`
  set C_const : ℝ := (N : ℝ) * R ^ (-s) * uniformPotential d s + farTailPot N x s W (R • z)
  let Q_D : S d → ℝ := fun a => (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s))
    (R • (w : Amb d)) ∂(sigma d)
  have hPext_id : ∀ a : S d, R • (a : Amb d) ∈ D →
      P_ext0 (R • (a : Amb d)) - Q_D a = (∑ j ∈ I_out, kR a (x j)) - C_const := by
    intro a haD
    -- `farTailK (R • a) b = 0` for `b ∈ D`, so `farTailPot (R • a) = ptsEvalOn x Dᶜ (farTailK (R • a))`
    have hfar_Dc : farTailPot N x s W (R • (a : Amb d)) =
        ptsEvalOn d N N x Dᶜ (farTailK s W (R • (a : Amb d))) := by
      unfold farTailPot
      rw [← ptsEvalOn_univ_eq_nuEval]
      have huniv : (Set.univ : Set (Amb d)) = D ∪ Dᶜ := (Set.union_compl_self D).symm
      have hzero_D : ∀ w : S d, R • (w : Amb d) ∈ D → farTailK s W (R • (a : Amb d)) (R • (w : Amb d)) = 0 := by
        intro w hw
        apply farTailK_zero_of_le hW1
        have htri := norm_sub_le (R • (a : Amb d) - R • z) (R • (w : Amb d) - R • z)
        have hsub : R • (a : Amb d) - R • z - (R • (w : Amb d) - R • z) =
            R • (a : Amb d) - R • (w : Amb d) := by abel
        rw [hsub] at htri; linarith [hD_2W _ haD, hD_2W _ hw]
      unfold ptsEvalOn; dsimp only
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : R • (x j : Amb d) ∈ D
        · rw [Set.indicator_univ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj), hzero_D _ hj]
        · rw [Set.indicator_univ, Set.indicator_of_mem (Set.mem_compl hj)]
      · congr 1
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only
        by_cases hw : R • (w : Amb d) ∈ D
        · rw [Set.indicator_univ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw), hzero_D _ hw]
        · rw [Set.indicator_univ, Set.indicator_of_mem (Set.mem_compl hw)]
    have hsum_K : (fun b : Amb d => stressChi (‖R • (a : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) *
          ‖R • (a : Amb d) - b‖ ^ (-s) + farTailK s W (R • (a : Amb d)) b) =
        fun b => ‖R • (a : Amb d) - b‖ ^ (-s) := by
      ext b; unfold farTailK; ring
    have hr_Dc := (integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd MeasurableSet.univ hD_meas.compl
      (K := fun x y => ‖x - y‖ ^ (-s))
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
      zero_le_one (fun x y => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])).1 a
    have hnear_int : Integrable (fun w : S d => Dᶜ.indicator (fun b =>
        stressChi (‖R • (a : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) * ‖R • (a : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d))) (sigma d) := by
      have hm1 : Measurable (fun b : Amb d => stressChi (‖R • (a : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W))) :=
        (stressChi_contDiff.continuous.comp ((continuous_norm.comp (continuous_const.sub continuous_id)).div_const _)).measurable
      have hm2 : Measurable (fun b : Amb d => ‖R • (a : Amb d) - b‖ ^ (-s)) :=
        (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const (-s)
      have haesm : AEStronglyMeasurable (fun w : S d => Dᶜ.indicator (fun b =>
          stressChi (‖R • (a : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) * ‖R • (a : Amb d) - b‖ ^ (-s))
          (R • (w : Amb d))) (sigma d) := by
        have hm_f : Measurable (fun w : S d => R • (w : Amb d)) := (continuous_subtype_val.const_smul R).measurable
        refine (((hm1.mul hm2).comp hm_f).indicator (hm_f hD_meas.compl)).aestronglyMeasurable.congr ?_
        filter_upwards with w
        by_cases hw : R • (w : Amb d) ∈ Dᶜ
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ (fun w : S d => R • (w : Amb d)) ⁻¹' Dᶜ from hw)]; rfl
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show w ∉ (fun w : S d => R • (w : Amb d)) ⁻¹' Dᶜ from hw)]
      refine hr_Dc.mono' haesm (Eventually.of_forall fun w => ?_)
      by_cases hw : R • (w : Amb d) ∈ Dᶜ
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (stressChi_nonneg _) (by positivity))]
        exact mul_le_of_le_one_left (by positivity) (stressChi_le_one _)
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, norm_zero]
    have hfar_int : Integrable (fun w : S d => Dᶜ.indicator (farTailK s W (R • (a : Amb d)))
        (R • (w : Amb d))) (sigma d) := by
      have h1 : (fun w : S d => Dᶜ.indicator (farTailK s W (R • (a : Amb d))) (R • (w : Amb d))) =
          fun w : S d => Dᶜ.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (w : Amb d)) -
            Dᶜ.indicator (fun b => stressChi (‖R • (a : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) *
              ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (w : Amb d)) := by
        ext w; by_cases hw : R • (w : Amb d) ∈ Dᶜ
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Set.indicator_of_mem hw]; unfold farTailK; ring
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, sub_zero]
      rw [h1]; exact hr_Dc.sub hnear_int
    have htot_Dc : ptsEvalOn d N N x Dᶜ (fun b => stressChi (‖R • (a : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) *
          ‖R • (a : Amb d) - b‖ ^ (-s)) + farTailPot N x s W (R • (a : Amb d)) =
        ptsEvalOn d N N x Dᶜ (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) := by
      rw [hfar_Dc, ← ptsEvalOn_add hnear_int hfar_int, hsum_K]
    have hQ_tot : Q_D a + (N : ℝ) * ∫ w : S d, Dᶜ.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d) = (N : ℝ) * R ^ (-s) * uniformPotential d s := by
      have hr_D := (integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd MeasurableSet.univ hD_meas
        (K := fun x y => ‖x - y‖ ^ (-s))
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
        zero_le_one (fun x y => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])).1 a
      have hadd_ind : (fun w : S d => D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (w : Amb d)) +
            Dᶜ.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (w : Amb d))) =
          fun w : S d => R ^ (-s) * ‖(w : Amb d) - (a : Amb d)‖ ^ (-s) := by
        ext w
        have h1 : D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (w : Amb d)) +
            Dᶜ.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (w : Amb d)) =
            ‖R • (a : Amb d) - R • (w : Amb d)‖ ^ (-s) := by
          by_cases hw : R • (w : Amb d) ∈ D
          · rw [Set.indicator_of_mem hw, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw), add_zero]
          · rw [Set.indicator_of_notMem hw, Set.indicator_of_mem (Set.mem_compl hw), zero_add]
        rw [h1, norm_sub_rev (R • (a : Amb d)), ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
          Real.mul_rpow hR_pos.le (norm_nonneg _)]
      dsimp only [Q_D]
      rw [← mul_add, ← integral_add hr_D hr_Dc, hadd_ind, integral_const_mul, (integral_riesz_sigma hd hsd a).2]; ring
    have hsum_out : (∑ j : Fin N, Dᶜ.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) (R • (x j : Amb d))) =
        ∑ j ∈ I_out, kR a (x j) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (x j : Amb d) ∈ D
      · simp [hj]
      · simp [hj, kR]
    dsimp only [P_ext0, C_const]
    have hpe_Dc : ptsEvalOn d N N x Dᶜ (fun b => ‖R • (a : Amb d) - b‖ ^ (-s)) =
        (∑ j ∈ I_out, kR a (x j)) - (N : ℝ) * ∫ w : S d, Dᶜ.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s))
          (R • (w : Amb d)) ∂(sigma d) := by
      unfold ptsEvalOn; dsimp only; rw [hsum_out]
    linarith [htot_Dc, hpe_Dc, hQ_tot]
  -- Rewrite BOTH sides of the goal using `hPext_id`
  set Q_DD : ℝ := (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
    D.indicator (fun a => D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))
      ∂(sigma d) ∂(sigma d)
  set I_Pext : ℝ := (N : ℝ) * ∫ w : S d, D.indicator P_ext0 (R • (w : Amb d)) ∂(sigma d)
  have hlhs_eq : localEnergy d N N x D s + 2 * ptsEvalOn d N N x D P_ext0 =
      (∑ i ∈ I_in, ∑ j ∈ I_in, if i = j then (0 : ℝ) else kR (x i) (x j)) +
      2 * (∑ i ∈ I_in, ∑ j ∈ I_out, kR (x i) (x j)) +
      Q_DD - 2 * (I_in.card : ℝ) * C_const - 2 * I_Pext := by
    have hcomb : ∑ i ∈ I_in, (P_ext0 (R • (x i : Amb d)) - Q_D (x i)) =
        (∑ i ∈ I_in, ∑ j ∈ I_out, kR (x i) (x j)) - (I_in.card : ℝ) * C_const := by
      rw [Finset.sum_congr rfl fun i hi => hPext_id (x i) (Finset.mem_filter.mp hi).2,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib] at hcomb
    have hexp := localEnergy_add_two_ptsEvalOn_filter_eq (N := N) (s := s) (D := D) hcfg.hmin.1 P_ext0
    dsimp only at hexp
    linarith [hexp, hcomb]
  have hrhs_eq : localEnergy d N I_in.card pts' D s + 2 * ptsEvalOn d N I_in.card pts' D P_ext0 =
      (∑ k₁ : Fin I_in.card, ∑ k₂ : Fin I_in.card, if k₁ = k₂ then (0 : ℝ) else kR (pts' k₁) (pts' k₂)) +
      2 * (∑ k : Fin I_in.card, ∑ j ∈ I_out, kR (pts' k) (x j)) +
      Q_DD - 2 * (I_in.card : ℝ) * C_const - 2 * I_Pext := by
    have hcomb : ∑ k : Fin I_in.card, (P_ext0 (R • (pts' k : Amb d)) - Q_D (pts' k)) =
        (∑ k : Fin I_in.card, ∑ j ∈ I_out, kR (pts' k) (x j)) - (I_in.card : ℝ) * C_const := by
      rw [Finset.sum_congr rfl fun k _ => hPext_id (pts' k) (hmem' k),
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib] at hcomb
    have hexp := localEnergy_add_two_ptsEvalOn_eq (s := s) (D := D) hinj' hmem' P_ext0
    dsimp only at hexp
    linarith [hexp, hcomb]
  rw [hlhs_eq, hrhs_eq]; linarith

/-! ## Section 2: Cardinality Repair (Deletion `n > m` and Addition `n < m`) -/

/-- Symmetry-averaging deletion repair (`m < n`, `2 ≤ n`): pick an `m`-subset of `pts`
whose `localEnergy + 2 * ptsEvalOn ... P_ext0` exceeds that of `pts` by at most
`2 * r * (B_pot + B_ext) + (r * (r - 1) / (n - 1)) * B_Q`. -/
lemma repair_delete_bound {d N n m : ℕ} {s : ℝ} (hs_pos : 0 < s)
    (hn2 : 2 ≤ n) (hmn : m < n) {D : Set (Amb d)}
    {pts : Fin n → S d} (hinj : Function.Injective pts)
    (hmem : ∀ i : Fin n, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) ∈ D)
    {P_ext0 : Amb d → ℝ} {B_pot B_ext B_Q : ℝ}
    (_hB_pot : 0 ≤ B_pot) (_hB_ext : 0 ≤ B_ext) (_hB_Q : 0 ≤ B_Q)
    (hpot_bd : ∀ i : Fin n, |ptsEvalOn d N n pts D (fun b =>
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) - b‖ ^ (-s))| ≤ B_pot)
    (hext_bd : ∀ i : Fin n, |P_ext0 (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d))| ≤ B_ext)
    (hQ_bd : ∀ i : Fin n, (N : ℝ) * ∫ w : S d, D.indicator (fun b =>
      ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) - b‖ ^ (-s))
      (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d)) ∂(sigma d) ≤ B_Q) :
    let r : ℝ := (n : ℝ) - (m : ℝ)
    ∃ pts' : Fin m → S d, Function.Injective pts' ∧
      (∀ k : Fin m, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts' k : Amb d) ∈ D) ∧
      localEnergy d N m pts' D s + 2 * ptsEvalOn d N m pts' D P_ext0 ≤
        localEnergy d N n pts D s + 2 * ptsEvalOn d N n pts D P_ext0 +
          2 * r * (B_pot + B_ext) + (r * (r - 1) / ((n : ℝ) - 1)) * B_Q := by
  intro r
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let kR : S d → S d → ℝ := fun a b => ‖R • (a : Amb d) - R • (b : Amb d)‖ ^ (-s)
  let Q_D : S d → ℝ := fun a => (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s))
    (R • (w : Amb d)) ∂(sigma d)
  set P_m : Finset (Finset (Fin n)) := Finset.powersetCard m (Finset.univ : Finset (Fin n))
  have hPm_card_pos : 0 < P_m.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  have hPm_ne : P_m.Nonempty := Finset.card_pos.mp hPm_card_pos
  have hPm_r_pos : (0 : ℝ) < (P_m.card : ℝ) := by exact_mod_cast hPm_card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  -- Double counting via `Equiv.Perm`: `#{s ∈ P_m | i ∈ s}` is constant in `i`
  have hcount1 : ∀ i : Fin n,
      ((P_m.filter (fun s => i ∈ s)).card : ℝ) = ((m : ℝ) / (n : ℝ)) * (P_m.card : ℝ) := by
    have hconst : ∀ i j : Fin n, (P_m.filter (fun s => i ∈ s)).card = (P_m.filter (fun s => j ∈ s)).card := by
      intro i j
      let σ : Equiv.Perm (Fin n) := Equiv.swap i j
      refine Finset.card_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_
      · intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hcard : (s.map σ.toEmbedding).card = m := by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hs'.1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
        exact Finset.mem_map.mpr ⟨i, hs'.2, by simp [σ]⟩
      · intro s₁ _ s₂ _ heq
        ext a; constructor <;> intro ha
        · have : σ a ∈ s₁.map σ.toEmbedding := Finset.mem_map.mpr ⟨a, ha, rfl⟩
          rw [heq] at this; obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp this
          exact (σ.injective hba) ▸ hb
        · have : σ a ∈ s₂.map σ.toEmbedding := Finset.mem_map.mpr ⟨a, ha, rfl⟩
          rw [← heq] at this; obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp this
          exact (σ.injective hba) ▸ hb
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        refine ⟨t.map σ.toEmbedding, ?_, ?_⟩
        · have hcard : (t.map σ.toEmbedding).card = m := by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp ht'.1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
            Finset.mem_map.mpr ⟨j, ht'.2, by simp [σ]⟩⟩
        · ext a; simp [σ]
    intro i
    have hsum : (∑ j : Fin n, ((P_m.filter (fun s => j ∈ s)).card : ℝ)) = (m : ℝ) * (P_m.card : ℝ) := by
      have hnat : (∑ j : Fin n, (P_m.filter (fun s => j ∈ s)).card) = m * P_m.card := by
        have h1 : ∀ j : Fin n, (P_m.filter (fun s => j ∈ s)).card = ∑ s ∈ P_m, if j ∈ s then 1 else 0 := fun j => by
          rw [Finset.card_filter]
        simp_rw [h1]; rw [Finset.sum_comm]
        calc ∑ s ∈ P_m, ∑ j : Fin n, (if j ∈ s then 1 else 0)
            = ∑ s ∈ P_m, s.card := Finset.sum_congr rfl fun s _ => by rw [← Finset.card_filter]; simp
          _ = ∑ _s ∈ P_m, m := Finset.sum_congr rfl fun s hs => (Finset.mem_powersetCard.mp hs).2
          _ = m * P_m.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    have hlhs : (∑ j : Fin n, ((P_m.filter (fun s => j ∈ s)).card : ℝ)) =
        (n : ℝ) * ((P_m.filter (fun s => i ∈ s)).card : ℝ) := by
      trans ∑ _j : Fin n, ((P_m.filter (fun s => i ∈ s)).card : ℝ)
      · exact Finset.sum_congr rfl fun j _ => by exact_mod_cast hconst j i
      · simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs] at hsum
    field_simp [hn_pos.ne']; linarith
  -- Double counting via `Equiv.Perm`: `#{s ∈ P_m | i ∈ s ∧ j ∈ s}` is constant in distinct `(i, j)`
  have hcount2 : ∀ i j : Fin n, i ≠ j →
      ((P_m.filter (fun s => i ∈ s ∧ j ∈ s)).card : ℝ) =
        ((m : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) * (P_m.card : ℝ) := by
    have hconst2 : ∀ i₁ j₁ i₂ j₂ : Fin n, i₁ ≠ j₁ → i₂ ≠ j₂ →
        (P_m.filter (fun s => i₁ ∈ s ∧ j₁ ∈ s)).card = (P_m.filter (fun s => i₂ ∈ s ∧ j₂ ∈ s)).card := by
      intro i₁ j₁ i₂ j₂ hne1 hne2
      -- Construct `σ : Equiv.Perm (Fin n)` with `σ i₁ = i₂` and `σ j₁ = j₂`
      have hex_perm : ∃ σ : Equiv.Perm (Fin n), σ i₁ = i₂ ∧ σ j₁ = j₂ := by
        let σ₁ := Equiv.swap i₁ i₂
        have hne_s : σ₁ j₁ ≠ i₂ := fun h => hne1 (σ₁.injective (by rw [h]; simp [σ₁]))
        let σ₂ := Equiv.swap (σ₁ j₁) j₂
        refine ⟨σ₁.trans σ₂, ?_, ?_⟩
        · simp only [Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
          exact Equiv.swap_apply_of_ne_of_ne hne_s.symm hne2
        · simp only [Equiv.trans_apply, σ₂, Equiv.swap_apply_left]
      obtain ⟨σ, hσ1, hσ2⟩ := hex_perm
      refine Finset.card_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_
      · intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hcard : (s.map σ.toEmbedding).card = m := by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hs'.1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
          Finset.mem_map.mpr ⟨i₁, hs'.2.1, hσ1⟩, Finset.mem_map.mpr ⟨j₁, hs'.2.2, hσ2⟩⟩
      · intro s₁ _ s₂ _ heq
        ext a; constructor <;> intro ha
        · have : σ a ∈ s₁.map σ.toEmbedding := Finset.mem_map.mpr ⟨a, ha, rfl⟩
          rw [heq] at this; obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp this
          exact (σ.injective hba) ▸ hb
        · have : σ a ∈ s₂.map σ.toEmbedding := Finset.mem_map.mpr ⟨a, ha, rfl⟩
          rw [← heq] at this; obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp this
          exact (σ.injective hba) ▸ hb
      · intro t ht
        have ht' := Finset.mem_filter.mp ht
        refine ⟨t.map σ.symm.toEmbedding, ?_, ?_⟩
        · have hcard : (t.map σ.symm.toEmbedding).card = m := by
            rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp ht'.1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
            Finset.mem_map.mpr ⟨i₂, ht'.2.1, by simp [← hσ1]⟩,
            Finset.mem_map.mpr ⟨j₂, ht'.2.2, by simp [← hσ2]⟩⟩
        · ext a; simp
    intro i j hij
    have hsum : (∑ i' : Fin n, ∑ j' : Fin n, if i' = j' then (0 : ℝ) else
          ((P_m.filter (fun s => i' ∈ s ∧ j' ∈ s)).card : ℝ)) =
        (m : ℝ) * ((m : ℝ) - 1) * (P_m.card : ℝ) := by
      have h1 : ∀ i' j' : Fin n, (if i' = j' then (0 : ℝ) else ((P_m.filter (fun s => i' ∈ s ∧ j' ∈ s)).card : ℝ)) =
          ∑ s ∈ P_m, if i' ∈ s ∧ j' ∈ s ∧ i' ≠ j' then (1 : ℝ) else 0 := fun i' j' => by
        by_cases h : i' = j'
        · simp [h]
        · simp only [h, ite_false, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun s _ => by simp [h]
      simp_rw [h1]
      have hswap_in : (∑ i' : Fin n, ∑ j' : Fin n, ∑ S_m ∈ P_m, if i' ∈ S_m ∧ j' ∈ S_m ∧ i' ≠ j' then (1 : ℝ) else 0) =
          ∑ i' : Fin n, ∑ S_m ∈ P_m, ∑ j' : Fin n, if i' ∈ S_m ∧ j' ∈ S_m ∧ i' ≠ j' then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap_in]
      calc ∑ i' : Fin n, ∑ S_m ∈ P_m, ∑ j' : Fin n, (if i' ∈ S_m ∧ j' ∈ S_m ∧ i' ≠ j' then (1 : ℝ) else 0)
          = ∑ S_m ∈ P_m, ∑ i' : Fin n, ∑ j' : Fin n, (if i' ∈ S_m ∧ j' ∈ S_m ∧ i' ≠ j' then (1 : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ S_m ∈ P_m, ((S_m.card : ℝ) * ((S_m.card : ℝ) - 1)) := by
            refine Finset.sum_congr rfl fun S_m _ => ?_
            have hin : (∑ i' : Fin n, ∑ j' : Fin n, if i' ∈ S_m ∧ j' ∈ S_m ∧ i' ≠ j' then (1 : ℝ) else 0) =
                ∑ i' ∈ S_m, ∑ j' ∈ S_m, if i' = j' then (0 : ℝ) else 1 := by
              have hf1 : ∀ f : Fin n → ℝ, ∑ i' ∈ S_m, f i' = ∑ i' : Fin n, if i' ∈ S_m then f i' else 0 := fun f => by
                rw [← Finset.sum_filter]; congr 1; ext i'; simp
              rw [hf1]; refine Finset.sum_congr rfl fun i' _ => ?_
              by_cases hi' : i' ∈ S_m
              · simp only [hi', ite_true, true_and, hf1]
                refine Finset.sum_congr rfl fun j' _ => by
                  by_cases hj' : j' ∈ S_m <;> by_cases hne : i' = j' <;> simp [hj', hne]
              · simp [hi']
            rw [hin]
            have hdiag : ∀ i' ∈ S_m, (∑ j' ∈ S_m, if i' = j' then (0 : ℝ) else 1) = (S_m.card : ℝ) - 1 := fun i' hi' => by
              have hadd : (∑ j' ∈ S_m, if i' = j' then (0 : ℝ) else 1) + (∑ j' ∈ S_m, if i' = j' then (1 : ℝ) else 0) =
                  (S_m.card : ℝ) := by
                rw [← Finset.sum_add_distrib]
                trans ∑ _j' ∈ S_m, (1 : ℝ)
                · refine Finset.sum_congr rfl fun j' _ => by split_ifs <;> ring
                · simp
              have h1s : (∑ j' ∈ S_m, if i' = j' then (1 : ℝ) else 0) = 1 := by simp [hi']
              linarith
            rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ _S_m ∈ P_m, ((m : ℝ) * ((m : ℝ) - 1)) := Finset.sum_congr rfl fun S_m hs => by
            rw [(Finset.mem_powersetCard.mp hs).2]
        _ = (m : ℝ) * ((m : ℝ) - 1) * (P_m.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hlhs : (∑ i' : Fin n, ∑ j' : Fin n, if i' = j' then (0 : ℝ) else
          ((P_m.filter (fun s => i' ∈ s ∧ j' ∈ s)).card : ℝ)) =
        (n : ℝ) * ((n : ℝ) - 1) * ((P_m.filter (fun s => i ∈ s ∧ j ∈ s)).card : ℝ) := by
      have hconst_r : ∀ i' j' : Fin n, (if i' = j' then (0 : ℝ) else
            ((P_m.filter (fun s => i' ∈ s ∧ j' ∈ s)).card : ℝ)) =
          (if i' = j' then (0 : ℝ) else 1) * ((P_m.filter (fun s => i ∈ s ∧ j ∈ s)).card : ℝ) := fun i' j' => by
        by_cases h : i' = j'
        · simp [h]
        · simp only [h, ite_false, one_mul]; exact_mod_cast hconst2 i' j' i j h hij
      simp_rw [hconst_r, ← Finset.sum_mul]
      congr 1
      have hrow : ∀ i' : Fin n, (∑ j' : Fin n, if i' = j' then (0 : ℝ) else (1 : ℝ)) = (n : ℝ) - 1 := fun i' => by
        have hadd : (∑ j' : Fin n, if i' = j' then (0 : ℝ) else (1 : ℝ)) +
            (∑ j' : Fin n, if i' = j' then (1 : ℝ) else 0) = (n : ℝ) := by
          rw [← Finset.sum_add_distrib]
          trans ∑ _j' : Fin n, (1 : ℝ)
          · refine Finset.sum_congr rfl fun j' _ => by split_ifs <;> ring
          · simp
        have h1s : (∑ j' : Fin n, if i' = j' then (1 : ℝ) else 0) = 1 := by simp
        linarith
      rw [Finset.sum_congr rfl fun i' _ => hrow i', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hlhs] at hsum
    have hdenom : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero hn_pos.ne' hn1_pos.ne'
    field_simp [hdenom]; linarith
  -- Define functional `Φ(s) := localEnergy pts_s D + 2 * ptsEvalOn pts_s D P_ext0` for each `s ∈ P_m`
  let valS : Finset (Fin n) → ℝ := fun S_m =>
    (∑ i ∈ S_m, ∑ j ∈ S_m, if i = j then (0 : ℝ) else kR (pts i) (pts j)) -
    2 * (∑ i ∈ S_m, Q_D (pts i)) + 2 * (∑ i ∈ S_m, P_ext0 (R • (pts i : Amb d)))
  have hval_diff : ∀ (S_m : Finset (Fin n)) (hs : S_m ∈ P_m),
      let pts_s : Fin m → S d := fun k => pts ((S_m.equivFin.trans (finCongr (Finset.mem_powersetCard.mp hs).2)).symm k).1
      localEnergy d N m pts_s D s + 2 * ptsEvalOn d N m pts_s D P_ext0 -
        (localEnergy d N n pts D s + 2 * ptsEvalOn d N n pts D P_ext0) =
      valS S_m - valS Finset.univ := by
    intro S_m hs pts_s
    let e_s : S_m ≃ Fin m := S_m.equivFin.trans (finCongr (Finset.mem_powersetCard.mp hs).2)
    have hpts_s_def : ∀ k : Fin m, pts_s k = pts (e_s.symm k).1 := fun _ => rfl
    have hinj_s : Function.Injective pts_s := fun k₁ k₂ h => e_s.symm.injective (Subtype.ext (hinj h))
    have hmem_s : ∀ k : Fin m, R • (pts_s k : Amb d) ∈ D := fun k => hmem (e_s.symm k).1
    have hE_s : localEnergy d N m pts_s D s + 2 * ptsEvalOn d N m pts_s D P_ext0 =
        valS S_m + ((N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
          D.indicator (fun a => D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))
            ∂(sigma d) ∂(sigma d) -
          2 * (N : ℝ) * ∫ w : S d, D.indicator P_ext0 (R • (w : Amb d)) ∂(sigma d)) := by
      have hexp := localEnergy_add_two_ptsEvalOn_eq (s := s) (D := D) hinj_s hmem_s P_ext0
      dsimp only at hexp
      have h1 : (∑ k₁ : Fin m, ∑ k₂ : Fin m, if k₁ = k₂ then (0 : ℝ) else
            ‖R • (pts_s k₁ : Amb d) - R • (pts_s k₂ : Amb d)‖ ^ (-s)) =
          ∑ i ∈ S_m, ∑ j ∈ S_m, if i = j then (0 : ℝ) else kR (pts i) (pts j) := by
        rw [← Finset.sum_coe_sort S_m]
        refine (Fintype.sum_equiv e_s.symm _ _ fun k₁ => ?_)
        rw [← Finset.sum_coe_sort S_m]
        refine (Fintype.sum_equiv e_s.symm _ _ fun k₂ => ?_)
        rw [hpts_s_def k₁, hpts_s_def k₂]
        have heq : k₁ = k₂ ↔ (e_s.symm k₁).1 = (e_s.symm k₂).1 :=
          ⟨fun h => by rw [h], fun h => e_s.symm.injective (Subtype.ext h)⟩
        by_cases hij : (e_s.symm k₁).1 = (e_s.symm k₂).1 <;> simp [hij, heq, kR]
      have h2 : (∑ k : Fin m, Q_D (pts_s k)) = ∑ i ∈ S_m, Q_D (pts i) := by
        rw [← Finset.sum_coe_sort S_m]
        exact Fintype.sum_equiv e_s.symm _ _ fun k => by rw [hpts_s_def k]
      have h3 : (∑ k : Fin m, P_ext0 (R • (pts_s k : Amb d))) = ∑ i ∈ S_m, P_ext0 (R • (pts i : Amb d)) := by
        rw [← Finset.sum_coe_sort S_m]
        exact Fintype.sum_equiv e_s.symm _ _ fun k => by rw [hpts_s_def k]
      dsimp only [valS, Q_D] at h2 ⊢
      linarith [hexp, h1, h2, h3]
    have hE_n : localEnergy d N n pts D s + 2 * ptsEvalOn d N n pts D P_ext0 =
        valS Finset.univ + ((N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
          D.indicator (fun a => D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))
            ∂(sigma d) ∂(sigma d) -
          2 * (N : ℝ) * ∫ w : S d, D.indicator P_ext0 (R • (w : Amb d)) ∂(sigma d)) := by
      have hexp := localEnergy_add_two_ptsEvalOn_eq (s := s) (D := D) hinj hmem P_ext0
      dsimp only at hexp
      dsimp only [valS, Q_D, kR]
      exact hexp
    linarith
  -- Compute exact sum `∑ s ∈ P_m, (valS s - valS univ)`
  set β : ℝ := (m : ℝ) / (n : ℝ)
  set γ : ℝ := (m : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  set S_Z : ℝ := ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else kR (pts i) (pts j)
  set Q_Z : ℝ := ∑ i : Fin n, Q_D (pts i)
  set E_Z : ℝ := ∑ i : Fin n, P_ext0 (R • (pts i : Amb d))
  have havg1 : ∀ f : Fin n → ℝ, (∑ s ∈ P_m, ∑ i ∈ s, f i) = β * (P_m.card : ℝ) * ∑ i : Fin n, f i := fun f => by
    have h1 : ∀ s ∈ P_m, ∑ i ∈ s, f i = ∑ i : Fin n, if i ∈ s then f i else 0 := fun s _ => by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (∑ s ∈ P_m, if i ∈ s then f i else 0) = ((P_m.filter (fun s => i ∈ s)).card : ℝ) * f i := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h2, hcount1 i]
  have havg2 : (∑ s ∈ P_m, ∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℝ) else kR (pts i) (pts j)) =
      γ * (P_m.card : ℝ) * S_Z := by
    have h1 : ∀ s ∈ P_m, (∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : ℝ) else kR (pts i) (pts j)) =
        ∑ i : Fin n, ∑ j : Fin n, if i ∈ s ∧ j ∈ s ∧ i ≠ j then kR (pts i) (pts j) else 0 := fun s _ => by
      have hsf : s = Finset.univ.filter (· ∈ s) := by ext i; simp
      conv_lhs => rw [hsf]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [hi, ite_true, true_and, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ s <;> by_cases hne : i = j <;> simp [hj, hne]
      · simp [hi]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    dsimp only [S_Z]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      have h2 : (∑ s ∈ P_m, if i ∈ s ∧ j ∈ s ∧ i ≠ j then kR (pts i) (pts j) else 0) =
          ((P_m.filter (fun s => i ∈ s ∧ j ∈ s)).card : ℝ) * kR (pts i) (pts j) := by
        have hf : (∑ s ∈ P_m, if i ∈ s ∧ j ∈ s ∧ i ≠ j then kR (pts i) (pts j) else 0) =
            ∑ s ∈ P_m.filter (fun s => i ∈ s ∧ j ∈ s), kR (pts i) (pts j) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ => by simp [hij]
        rw [hf, Finset.sum_const, nsmul_eq_mul]
      rw [h2, hcount2 i j hij]
  have hsum_diff : ∑ s ∈ P_m, (valS s - valS Finset.univ) =
      (P_m.card : ℝ) * ((γ - 1) * (S_Z - Q_Z) + (γ - 2 * β + 1) * Q_Z + 2 * (β - 1) * E_Z) := by
    have hval_u : valS Finset.univ = S_Z - 2 * Q_Z + 2 * E_Z := rfl
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hval_u]
    have hsum_s : ∑ s ∈ P_m, valS s =
        γ * (P_m.card : ℝ) * S_Z - 2 * (β * (P_m.card : ℝ) * Q_Z) + 2 * (β * (P_m.card : ℝ) * E_Z) := by
      dsimp only [valS]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [havg2, havg1 (fun i => Q_D (pts i)), havg1 (fun i => P_ext0 (R • (pts i : Amb d)))]
    rw [hsum_s]; ring
  -- Bound the 3 terms in the average
  have hSZ_QZ : |S_Z - Q_Z| ≤ (n : ℝ) * B_pot := by
    have heq : S_Z - Q_Z = ∑ i : Fin n, ptsEvalOn d N n pts D (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s)) := by
      dsimp only [S_Z, Q_Z]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold ptsEvalOn; dsimp only [Q_D, kR]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hmem j)]
      by_cases hij : i = j
      · subst hij; simp [Real.zero_rpow (neg_ne_zero.mpr hs_pos.ne')]
      · simp [hij]
    rw [heq]
    calc |∑ i : Fin n, ptsEvalOn d N n pts D (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))|
        ≤ ∑ i : Fin n, |ptsEvalOn d N n pts D (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, B_pot := Finset.sum_le_sum fun i _ => hpot_bd i
      _ = (n : ℝ) * B_pot := by simp [Finset.sum_const, nsmul_eq_mul]
  have hEZ : |E_Z| ≤ (n : ℝ) * B_ext :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hext_bd i).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]))
  have hQZ_nn : 0 ≤ Q_Z := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun w => Set.indicator_nonneg (fun _ _ => by positivity) _)
  have hQZ_le : Q_Z ≤ (n : ℝ) * B_Q :=
    (Finset.sum_le_sum fun i _ => hQ_bd i).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hr_pos : 0 < r := by
    dsimp only [r]
    have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hγ_1 : |γ - 1| ≤ 2 * r / (n : ℝ) := by
    have h1 : 1 - γ = r * ((n : ℝ) + (m : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      dsimp only [γ, r]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
    have hnm_le : (n : ℝ) + (m : ℝ) - 1 ≤ 2 * ((n : ℝ) - 1) := by
      have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hnm_nn : 0 ≤ (n : ℝ) + (m : ℝ) - 1 := by linarith
    have hnonneg : 0 ≤ 1 - γ := by rw [h1]; positivity
    rw [abs_of_nonpos (by linarith), neg_sub, h1]
    calc r * ((n : ℝ) + (m : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))
        ≤ r * (2 * ((n : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnm_le hr_pos.le) (by positivity)
      _ = 2 * r / (n : ℝ) := by field_simp [hn_pos.ne', hn1_pos.ne']
  have hβ_1 : |β - 1| = r / (n : ℝ) := by
    have h1 : β - 1 = -(r / (n : ℝ)) := by dsimp only [β, r]; field_simp [hn_pos.ne']; ring
    rw [h1, abs_neg, abs_of_pos (div_pos hr_pos hn_pos)]
  have hcoeff_Q : γ - 2 * β + 1 = r * (r - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp only [γ, β, r]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hr1_nn : 0 ≤ r - 1 := by
    dsimp only [r]
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have havg_bd : (γ - 1) * (S_Z - Q_Z) + (γ - 2 * β + 1) * Q_Z + 2 * (β - 1) * E_Z ≤
      2 * r * (B_pot + B_ext) + (r * (r - 1) / ((n : ℝ) - 1)) * B_Q := by
    have ht1 : (γ - 1) * (S_Z - Q_Z) ≤ 2 * r * B_pot := by
      calc (γ - 1) * (S_Z - Q_Z) ≤ |(γ - 1) * (S_Z - Q_Z)| := le_abs_self _
        _ = |γ - 1| * |S_Z - Q_Z| := abs_mul _ _
        _ ≤ (2 * r / (n : ℝ)) * ((n : ℝ) * B_pot) :=
            mul_le_mul hγ_1 hSZ_QZ (abs_nonneg _) (by positivity)
        _ = 2 * r * B_pot := by field_simp [hn_pos.ne']
    have ht2 : (γ - 2 * β + 1) * Q_Z ≤ (r * (r - 1) / ((n : ℝ) - 1)) * B_Q := by
      rw [hcoeff_Q]
      calc r * (r - 1) / ((n : ℝ) * ((n : ℝ) - 1)) * Q_Z
          ≤ r * (r - 1) / ((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) * B_Q) :=
            mul_le_mul_of_nonneg_left hQZ_le (by positivity)
        _ = (r * (r - 1) / ((n : ℝ) - 1)) * B_Q := by field_simp [hn_pos.ne', hn1_pos.ne']
    have ht3 : 2 * (β - 1) * E_Z ≤ 2 * r * B_ext := by
      calc 2 * (β - 1) * E_Z ≤ |2 * (β - 1) * E_Z| := le_abs_self _
        _ = 2 * |β - 1| * |E_Z| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * (r / (n : ℝ)) * ((n : ℝ) * B_ext) := by
            rw [hβ_1]; exact mul_le_mul_of_nonneg_left hEZ (by positivity)
        _ = 2 * r * B_ext := by field_simp [hn_pos.ne']
    linarith
  -- Pick `s ∈ P_m` achieving `≤` average
  set M_err : ℝ := 2 * r * (B_pot + B_ext) + (r * (r - 1) / ((n : ℝ) - 1)) * B_Q
  have hsum_le : ∑ s ∈ P_m, (valS s - valS Finset.univ) ≤ ∑ _s ∈ P_m, M_err := by
    rw [hsum_diff, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left havg_bd hPm_r_pos.le
  obtain ⟨s0, hs0_mem, hs0_le⟩ := Finset.exists_le_of_sum_le hPm_ne hsum_le
  let e_s0 : s0 ≃ Fin m := s0.equivFin.trans (finCongr (Finset.mem_powersetCard.mp hs0_mem).2)
  let pts' : Fin m → S d := fun k => pts (e_s0.symm k).1
  refine ⟨pts', fun k₁ k₂ heq => e_s0.symm.injective (Subtype.ext (hinj heq)),
    fun k => hmem (e_s0.symm k).1, ?_⟩
  have hd := hval_diff s0 hs0_mem
  linarith

/-- Inductive addition repair (`n < m`): add `k` points inside `D` one at a time by averaging
over `D` with respect to `sigma d`, incurring at most `2 * k * B_avg + k * (k - 1) * B_step`. -/
lemma repair_add_bound {d N n : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {s : ℝ} (_hs_pos : 0 < s) (hsd : s < (d : ℝ))
    {D : Set (Amb d)} (hD_meas : MeasurableSet D)
    (hD_pos : 0 < (sigma d).real {w : S d | ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) ∈ D})
    {pts : Fin n → S d} (hinj : Function.Injective pts)
    (hmem : ∀ i : Fin n, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) ∈ D)
    {P_ext0 : Amb d → ℝ} {B_avg B_step : ℝ}
    (hPext_int : Integrable (fun w : S d => D.indicator P_ext0 (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d))) (sigma d))
    (havg_bd : ∫ w in {w : S d | ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) ∈ D},
      (ptsEvalOn d N n pts D (fun b => ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) - b‖ ^ (-s)) +
        P_ext0 (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d))) ∂(sigma d) ≤
      B_avg * (sigma d).real {w : S d | ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) ∈ D})
    (hstep_bd : ∀ a : S d, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (a : Amb d) ∈ D →
      ∫ w in {w : S d | ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) ∈ D},
        ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (a : Amb d)‖ ^ (-s) ∂(sigma d) ≤
      B_step * (sigma d).real {w : S d | ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) ∈ D}) :
    ∀ k : ℕ, ∃ Y : Fin (n + k) → S d,
      Function.Injective Y ∧
      (∀ i : Fin n, Y (Fin.castAdd k i) = pts i) ∧
      (∀ i : Fin (n + k), ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (Y i : Amb d) ∈ D) ∧
      localEnergy d N (n + k) Y D s + 2 * ptsEvalOn d N (n + k) Y D P_ext0 ≤
        localEnergy d N n pts D s + 2 * ptsEvalOn d N n pts D P_ext0 +
          2 * (k : ℝ) * B_avg + (k : ℝ) * ((k : ℝ) - 1) * B_step := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  set S_D : Set (S d) := {w : S d | R • (w : Amb d) ∈ D}
  have hSD_meas : MeasurableSet S_D := (continuous_subtype_val.const_smul R).measurable hD_meas
  have hsing : ∀ a : S d, (sigma d) ({a} : Set (S d)) = 0 := fun a => by
    have heq : ({a} : Set (S d)) = {y : S d | ‖(y : Amb d) - (a : Amb d)‖ = 0} := by
      ext y; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, norm_eq_zero, sub_eq_zero]; exact Subtype.ext_iff
    rw [heq]; exact sigma_sphere_shell_eq_zero hd a 0
  -- Integrability of the base potential on `S_D`
  have hbase_int : IntegrableOn (fun w : S d =>
      ptsEvalOn d N n pts D (fun b => ‖R • (w : Amb d) - b‖ ^ (-s)) + P_ext0 (R • (w : Amb d))) S_D (sigma d) := by
    have h1 : IntegrableOn (fun w : S d => ∑ i : Fin n, ‖R • (w : Amb d) - R • (pts i : Amb d)‖ ^ (-s)) S_D (sigma d) := by
      refine (integrable_finsetSum _ fun i _ => ?_).integrableOn
      have hr := (integral_riesz_sigma hd hsd (pts i)).1.const_mul (R ^ (-s))
      refine hr.congr (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, Real.mul_rpow hR_pos.le (norm_nonneg _)]
    have h2 : IntegrableOn (fun w : S d => (N : ℝ) * ∫ y : S d,
        D.indicator (fun b => ‖R • (w : Amb d) - b‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d)) S_D (sigma d) := by
      have hrp := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ hD_meas
        (K := fun x y => ‖x - y‖ ^ (-s))
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
        zero_le_one (fun x y => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])).2.2
      exact ((hrp.integral_prod_left.const_mul (N : ℝ)).congr (Eventually.of_forall fun w => by
        dsimp only; simp only [Set.indicator_univ]; rfl)).integrableOn
    have h3 : IntegrableOn (fun w : S d => P_ext0 (R • (w : Amb d))) S_D (sigma d) := by
      have hi := (integrable_indicator_iff hSD_meas).mp (hPext_int.congr (Eventually.of_forall fun w => by
        dsimp only
        by_cases hw : R • (w : Amb d) ∈ D
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ S_D from hw)]
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show w ∉ S_D from hw)]))
      exact hi
    refine ((h1.sub h2).congr_fun (fun w _ => ?_) hSD_meas).add h3
    unfold ptsEvalOn; dsimp only
    exact congrArg (· - (N : ℝ) * ∫ y : S d, D.indicator (fun b => ‖R • (w : Amb d) - b‖ ^ (-s))
      (R • (y : Amb d)) ∂(sigma d))
      (Finset.sum_congr rfl fun i _ =>
        (Set.indicator_of_mem (hmem i) (fun b => ‖R • (w : Amb d) - b‖ ^ (-s))).symm)
  intro k
  induction k with
  | zero =>
    refine ⟨pts, hinj, fun i => rfl, hmem, by simp⟩
  | succ k ih =>
    obtain ⟨Y, hY_inj, hY_ext, hY_mem, hY_le⟩ := ih
    -- Define `Δ(w)` for adding one point `w ∈ S_D \ range Y`
    let Δ : S d → ℝ := fun w =>
      2 * (ptsEvalOn d N n pts D (fun b => ‖R • (w : Amb d) - b‖ ^ (-s)) + P_ext0 (R • (w : Amb d))) +
      2 * ∑ j : Fin k, ‖R • (w : Amb d) - R • (Y (Fin.natAdd n j) : Amb d)‖ ^ (-s)
    have hΔ_int : IntegrableOn Δ S_D (sigma d) := by
      have h2 : IntegrableOn (fun w : S d => ∑ j : Fin k,
          ‖R • (w : Amb d) - R • (Y (Fin.natAdd n j) : Amb d)‖ ^ (-s)) S_D (sigma d) := by
        refine (integrable_finsetSum _ fun j _ => ?_).integrableOn
        have hr := (integral_riesz_sigma hd hsd (Y (Fin.natAdd n j))).1.const_mul (R ^ (-s))
        refine hr.congr (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, Real.mul_rpow hR_pos.le (norm_nonneg _)]
      exact (hbase_int.const_mul 2).add (h2.const_mul 2)
    -- Upper bound `∫ w in S_D, Δ w ≤ (2 * B_avg + 2 * k * B_step) * (sigma d).real S_D`
    set M_step : ℝ := 2 * B_avg + 2 * (k : ℝ) * B_step
    have hΔ_avg : ∫ w in S_D, Δ w ∂(sigma d) ≤ M_step * (sigma d).real S_D := by
      have hsum_int : IntegrableOn (fun w : S d => ∑ j : Fin k,
          ‖R • (w : Amb d) - R • (Y (Fin.natAdd n j) : Amb d)‖ ^ (-s)) S_D (sigma d) := by
        refine (integrable_finsetSum _ fun j _ => ?_).integrableOn
        have hr := (integral_riesz_sigma hd hsd (Y (Fin.natAdd n j))).1.const_mul (R ^ (-s))
        refine hr.congr (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, Real.mul_rpow hR_pos.le (norm_nonneg _)]
      have heach_int : ∀ j : Fin k, IntegrableOn (fun w : S d =>
          ‖R • (w : Amb d) - R • (Y (Fin.natAdd n j) : Amb d)‖ ^ (-s)) S_D (sigma d) := fun j => by
        have hr := (integral_riesz_sigma hd hsd (Y (Fin.natAdd n j))).1.const_mul (R ^ (-s))
        exact (hr.congr (Eventually.of_forall fun w => by
          dsimp only
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
            Real.mul_rpow hR_pos.le (norm_nonneg _)])).integrableOn
      have hrew : ∫ w in S_D, Δ w ∂(sigma d) =
          2 * (∫ w in S_D, (ptsEvalOn d N n pts D (fun b => ‖R • (w : Amb d) - b‖ ^ (-s)) +
            P_ext0 (R • (w : Amb d))) ∂(sigma d)) +
          2 * ∑ j : Fin k, ∫ w in S_D, ‖R • (w : Amb d) - R • (Y (Fin.natAdd n j) : Amb d)‖ ^ (-s) ∂(sigma d) := by
        dsimp only [Δ]
        rw [integral_add (hbase_int.const_mul 2) (hsum_int.const_mul 2), integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun j _ => heach_int j]
      rw [hrew]
      have h2_le : ∑ j : Fin k, ∫ w in S_D, ‖R • (w : Amb d) - R • (Y (Fin.natAdd n j) : Amb d)‖ ^ (-s) ∂(sigma d) ≤
          (k : ℝ) * (B_step * (sigma d).real S_D) := by
        calc ∑ j : Fin k, ∫ w in S_D, ‖R • (w : Amb d) - R • (Y (Fin.natAdd n j) : Amb d)‖ ^ (-s) ∂(sigma d)
            ≤ ∑ _j : Fin k, (B_step * (sigma d).real S_D) :=
              Finset.sum_le_sum fun j _ => hstep_bd (Y (Fin.natAdd n j)) (hY_mem _)
          _ = (k : ℝ) * (B_step * (sigma d).real S_D) := by simp [Finset.sum_const, nsmul_eq_mul]
      dsimp only [M_step]; linarith [havg_bd]
    -- Show `∃ w ∈ S_D \ range Y, Δ w ≤ M_step`
    have hrange_zero : (sigma d) (Set.range Y) = 0 := by
      rw [show Set.range Y = ⋃ i : Fin (n + k), ({Y i} : Set (S d)) by ext y; simp [eq_comm]]
      exact measure_iUnion_null fun i => hsing (Y i)
    have hSD_diff_meas : MeasurableSet (S_D \ Set.range Y) :=
      hSD_meas.diff (Set.Finite.measurableSet (Set.finite_range Y))
    have hSD_diff_eq : (sigma d) (S_D \ Set.range Y) = (sigma d) S_D :=
      measure_sdiff_null hrange_zero
    have hSD_diff_real : (sigma d).real (S_D \ Set.range Y) = (sigma d).real S_D := by
      unfold Measure.real; rw [hSD_diff_eq]
    have hint_diff : ∫ w in S_D \ Set.range Y, Δ w ∂(sigma d) = ∫ w in S_D, Δ w ∂(sigma d) := by
      refine setIntegral_congr_set ?_
      rw [ae_eq_set]
      refine ⟨by rw [show (S_D \ Set.range Y) \ S_D = ∅ by ext x; simp]; simp, ?_⟩
      rw [show S_D \ (S_D \ Set.range Y) = S_D ∩ Set.range Y by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto]
      exact measure_mono_null Set.inter_subset_right hrange_zero
    have hex_w : ∃ w : S d, w ∈ S_D ∧ w ∉ Set.range Y ∧ Δ w ≤ M_step := by
      by_contra hall
      push Not at hall
      have hpos_int : 0 < ∫ w in S_D \ Set.range Y, (Δ w - M_step) ∂(sigma d) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsub : S_D \ Set.range Y ⊆ Function.support (fun w => Δ w - M_step) ∩ (S_D \ Set.range Y) :=
            fun w hw => ⟨sub_ne_zero.mpr (hall w hw.1 hw.2).ne', hw⟩
          have hpos_m : 0 < (sigma d) (S_D \ Set.range Y) := by
            rw [hSD_diff_eq]
            by_contra h0; push Not at h0
            have hle : (sigma d) S_D = 0 := le_antisymm h0 bot_le
            have hr0 : (sigma d).real S_D = 0 := by unfold Measure.real; rw [hle]; simp
            linarith
          exact lt_of_lt_of_le hpos_m (measure_mono hsub)
        · filter_upwards [ae_restrict_mem hSD_diff_meas] with w hw
          exact sub_nonneg.mpr (hall w hw.1 hw.2).le
        · exact (hΔ_int.mono_set Set.sdiff_subset).sub (integrableOn_const (measure_ne_top (sigma d) _))
      rw [integral_sub (hΔ_int.mono_set Set.sdiff_subset) (integrableOn_const (measure_ne_top (sigma d) _)),
        setIntegral_const, smul_eq_mul, hint_diff, hSD_diff_real] at hpos_int
      linarith
    obtain ⟨w, hw_SD, hw_nmem, hw_le⟩ := hex_w
    -- Extend `Y` to `Y' = Fin.snoc Y w` and check the exact increment `= Δ w`
    let Y' : Fin (n + (k + 1)) → S d := Fin.snoc Y w
    have hY'_inj : Function.Injective Y' := by
      intro i₁ i₂
      refine Fin.lastCases ?_ (fun i₁' => ?_) i₁
      · refine Fin.lastCases (fun _ => rfl) (fun i₂' heq => ?_) i₂
        simp only [Y', Fin.snoc_last, Fin.snoc_castSucc] at heq
        exact False.elim (hw_nmem ⟨i₂', heq.symm⟩)
      · refine Fin.lastCases (fun heq => ?_) (fun i₂' heq => ?_) i₂
        · simp only [Y', Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact False.elim (hw_nmem ⟨i₁', heq⟩)
        · simp only [Y', Fin.snoc_castSucc] at heq
          exact congr_arg Fin.castSucc (hY_inj heq)
    have hY'_ext : ∀ i : Fin n, Y' (Fin.castAdd (k + 1) i) = pts i := fun i => by
      have h1 : Fin.castAdd (k + 1) i = Fin.castSucc (Fin.castAdd k i) := by ext; simp
      rw [h1]; simp only [Y', Fin.snoc_castSucc]; exact hY_ext i
    have hY'_mem : ∀ i : Fin (n + (k + 1)), R • (Y' i : Amb d) ∈ D := fun i => by
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Y', Fin.snoc_last]; exact hw_SD
      · simp only [Y', Fin.snoc_castSucc]; exact hY_mem i'
    have hinc : (localEnergy d N (n + (k + 1)) Y' D s + 2 * ptsEvalOn d N (n + (k + 1)) Y' D P_ext0) -
        (localEnergy d N (n + k) Y D s + 2 * ptsEvalOn d N (n + k) Y D P_ext0) = Δ w := by
      let kR : S d → S d → ℝ := fun a b => ‖R • (a : Amb d) - R • (b : Amb d)‖ ^ (-s)
      let Q_D : S d → ℝ := fun a => (N : ℝ) * ∫ u : S d, D.indicator (fun b => ‖R • (a : Amb d) - b‖ ^ (-s))
        (R • (u : Amb d)) ∂(sigma d)
      have hE_form : ∀ {m' : ℕ} (Z : Fin m' → S d), Function.Injective Z → (∀ i, R • (Z i : Amb d) ∈ D) →
          localEnergy d N m' Z D s + 2 * ptsEvalOn d N m' Z D P_ext0 =
            (∑ i : Fin m', ∑ j : Fin m', if i = j then (0 : ℝ) else kR (Z i) (Z j)) -
            2 * (∑ i : Fin m', Q_D (Z i)) + 2 * (∑ i : Fin m', P_ext0 (R • (Z i : Amb d))) +
            ((N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
              D.indicator (fun a => D.indicator (fun b => ‖a - b‖ ^ (-s)) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))
                ∂(sigma d) ∂(sigma d) -
              2 * (N : ℝ) * ∫ u : S d, D.indicator P_ext0 (R • (u : Amb d)) ∂(sigma d)) :=
        fun Z hZ_inj hZ_mem => localEnergy_add_two_ptsEvalOn_eq (s := s) (D := D) hZ_inj hZ_mem P_ext0
      rw [hE_form Y' hY'_inj hY'_mem, hE_form Y hY_inj hY_mem]
      have hY'_last : Y' (Fin.last (n + k)) = w := by simp [Y']
      have hY'_cs : ∀ i : Fin (n + k), Y' i.castSucc = Y i := fun i => by simp [Y']
      have hne_l : ∀ i : Fin (n + k), Fin.last (n + k) ≠ i.castSucc := fun i => (Fin.castSucc_ne_last i).symm
      have hsum_snoc2 : (∑ i : Fin (n + (k + 1)), ∑ j : Fin (n + (k + 1)),
            if i = j then (0 : ℝ) else kR (Y' i) (Y' j)) =
          (∑ i : Fin (n + k), ∑ j : Fin (n + k), if i = j then (0 : ℝ) else kR (Y i) (Y j)) +
          2 * ∑ i : Fin (n + k), kR w (Y i) := by
        change (∑ i : Fin ((n + k) + 1), ∑ j : Fin ((n + k) + 1),
          if i = j then (0 : ℝ) else kR (Y' i) (Y' j)) = _
        rw [Fin.sum_univ_castSucc]
        simp_rw [Fin.sum_univ_castSucc]
        have hsym : ∀ i : Fin (n + k), kR (Y i) w = kR w (Y i) := fun i => by simp [kR, norm_sub_rev]
        simp only [hY'_cs, hY'_last, Fin.castSucc_inj, Fin.castSucc_ne_last, hne_l, ite_false, ite_true, hsym]
        rw [Finset.sum_add_distrib]; ring
      have hQ_snoc : (∑ i : Fin (n + (k + 1)), Q_D (Y' i)) = (∑ i : Fin (n + k), Q_D (Y i)) + Q_D w := by
        change (∑ i : Fin ((n + k) + 1), Q_D (Y' i)) = _
        rw [Fin.sum_univ_castSucc]; simp only [hY'_cs, hY'_last]
      have hP_snoc : (∑ i : Fin (n + (k + 1)), P_ext0 (R • (Y' i : Amb d))) =
          (∑ i : Fin (n + k), P_ext0 (R • (Y i : Amb d))) + P_ext0 (R • (w : Amb d)) := by
        change (∑ i : Fin ((n + k) + 1), P_ext0 (R • (Y' i : Amb d))) = _
        rw [Fin.sum_univ_castSucc]; simp only [hY'_cs, hY'_last]
      have hY_split : (∑ i : Fin (n + k), kR w (Y i)) =
          (∑ i : Fin n, kR w (pts i)) + ∑ j : Fin k, kR w (Y (Fin.natAdd n j)) := by
        rw [Fin.sum_univ_add]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hY_ext i]
      have hpe_w : ptsEvalOn d N n pts D (fun b => ‖R • (w : Amb d) - b‖ ^ (-s)) =
          (∑ i : Fin n, kR w (pts i)) - Q_D w := by
        unfold ptsEvalOn; dsimp only [Q_D, kR]; congr 1
        exact Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem i) _
      rw [hsum_snoc2, hQ_snoc, hP_snoc, hY_split]
      dsimp only [Δ]; rw [hpe_w]; ring
    refine ⟨Y', hY'_inj, hY'_ext, hY'_mem, ?_⟩
    push_cast
    dsimp only [M_step] at hw_le
    linarith

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
