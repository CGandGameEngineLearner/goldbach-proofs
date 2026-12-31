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

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

lemma ptsDoubleOn_shortRiesz_bound {d : ℕ} (hd : 2 ≤ d) {s c_sep : ℝ}
    (hs_pos : 0 < s) (hsd : s < (d : ℝ)) (hc_sep : 0 < c_sep) :
    ∃ C_sr : ℝ, 0 < C_sr ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {E₁ E₂ : Set (Amb d)} (_ : MeasurableSet E₁) (_ : MeasurableSet E₂)
        {M₁ M₂ V₁ : ℝ} (_ : 0 ≤ M₁) (_ : 0 ≤ M₂) (_ : 0 ≤ V₁),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
          R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁ ∧
            ∃ y : S d, R • (y : Amb d) ∈ E₂ ∧ ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2)).card : ℝ) ≤ M₁ →
        ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂ ∧
            ∃ y : S d, R • (y : Amb d) ∈ E₁ ∧ ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2)).card : ℝ) ≤ M₂ →
        (N : ℝ) * (sigma d).real {y₁ : S d | R • (y₁ : Amb d) ∈ E₁ ∧
            ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2} ≤ V₁ →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤
          C_sr * (M₁ + M₂ + V₁) := by
  obtain ⟨C_int, hC_int, hint_bd⟩ := shortRieszK_integral_bound hd hs_pos hsd
  obtain ⟨C_sum, hC_sum, hsum_bd⟩ := shortRieszK_sum_bound hd hs_pos hc_sep
  set C_sr : ℝ := C_sum + C_int
  refine ⟨C_sr, by positivity, fun {N n₁ n₂} hN {pts₁ pts₂ E₁ E₂} hE₁ hE₂ {M₁ M₂ V₁} hM₁ hM₂ hV₁ => ?_⟩
  intro R hsep₂ hsep₁₂ hcard1 hcard2 hvol1
  have hR_pos : 0 < R := scaleR_pos hN
  set I₁ : Finset (Fin n₁) := Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁ ∧
    ∃ y : S d, R • (y : Amb d) ∈ E₂ ∧ ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2)
  set I₂ : Finset (Fin n₂) := Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂ ∧
    ∃ y : S d, R • (y : Amb d) ∈ E₁ ∧ ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2)
  set S₁ : Set (S d) := {y₁ : S d | R • (y₁ : Amb d) ∈ E₁ ∧
    ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2}
  -- Bound each of the 4 terms in `ptsDoubleOn`
  -- Term 1: double sum `≤ M₁ * C_sum`
  have ht1 : |∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0| ≤ C_sum * M₁ := by
    have hnn : 0 ≤ ∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
        then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact shortRieszK_nonneg s _
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    have hfilt : (∑ i : Fin n₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0) =
        ∑ i ∈ I₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I₁
      · have hhi := (Finset.mem_filter.mp hi).2
        simp only [hhi, and_self, ite_true]
      · have hnot : ¬(R • (pts₁ i : Amb d) ∈ E₁ ∧ ∃ y : S d, R • (y : Amb d) ∈ E₂ ∧
            ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hc2
        · by_cases hd2 : ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2
          · exfalso; exact hnot ⟨hc2.2.1, pts₂ j, hc2.2.2, hd2⟩
          · push Not at hd2; exact shortRieszK_zero_of_two_le s hd2.le
        · rfl
    rw [hfilt]
    -- Reindex `{j // R • pts₂ j ∈ E₂}` as `pts₂'` so `shortRieszK_sum_bound` applies directly
    let J₂ : Finset (Fin n₂) := Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂)
    let eJ : Fin J₂.card ≃ {j : Fin n₂ // j ∈ J₂} := (Fintype.equivFinOfCardEq (Fintype.card_coe J₂)).symm
    let pts₂' : Fin J₂.card → S d := fun k => pts₂ (eJ k).1
    have hsep' : ∀ a b : Fin J₂.card, a ≠ b → c_sep ≤ ‖R • (pts₂' a : Amb d) - R • (pts₂' b : Amb d)‖ := by
      intro a b hab
      have hne : (eJ a).1 ≠ (eJ b).1 := fun h => hab (eJ.injective (Subtype.ext h))
      exact hsep₂ _ _ hne (Finset.mem_filter.mp (eJ a).2).2 (Finset.mem_filter.mp (eJ b).2).2
    have hinner : ∀ i ∈ I₁, (∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0) ≤ C_sum := by
      intro i hi
      have hi1 : R • (pts₁ i : Amb d) ∈ E₁ := (Finset.mem_filter.mp hi).2.1
      have hle_sum : (∑ j : Fin n₂,
            if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
            then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0) ≤
          ∑ k : Fin J₂.card,
            if pts₂' k ≠ pts₁ i ∧ c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂' k : Amb d)‖
            then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂' k : Amb d)) else 0 := by
        have h1 : (∑ j : Fin n₂,
              if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
              then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0) =
            ∑ j ∈ J₂, if pts₁ i ≠ pts₂ j then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
          · by_cases hne : pts₁ i ≠ pts₂ j <;> simp [hi1, hj, hne]
          · simp [hj]
        rw [h1, Finset.sum_subtype J₂ (fun _ => Iff.rfl)
            (fun j => if pts₁ i ≠ pts₂ j then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0),
          ← Fintype.sum_equiv eJ _ _ (fun _ => rfl)]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hne : pts₁ i ≠ pts₂' k
        · have hj2 : R • (pts₂' k : Amb d) ∈ E₂ := (Finset.mem_filter.mp (eJ k).2).2
          have hs := hsep₁₂ i (eJ k).1 hne hi1 hj2
          rw [ite_eq_left_iff.mpr (fun h => absurd hne h),
            ite_eq_left_iff.mpr (fun h => absurd ⟨hne.symm, hs⟩ h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
          by_cases h2 : pts₂' k ≠ pts₁ i ∧ c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂' k : Amb d)‖
          · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]; exact shortRieszK_nonneg s _
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
      exact hle_sum.trans (hsum_bd hN hsep' (pts₁ i))
    have hsum_le : (∑ i ∈ I₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0) ≤
        (I₁.card : ℝ) * C_sum := by
      refine (Finset.sum_le_sum hinner).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    calc (∑ i ∈ I₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0)
        ≤ (I₁.card : ℝ) * C_sum := hsum_le
      _ ≤ M₁ * C_sum := mul_le_mul_of_nonneg_right hcard1 hC_sum.le
      _ = C_sum * M₁ := mul_comm _ _
  -- Term 2: `N * ∑ i, E₁.indicator (∫ E₂.indicator shortRieszK) ≤ C_int * M₁`
  have ht2 : |(N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
      ∫ y : S d, E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
      (R • (pts₁ i : Amb d))| ≤ C_int * M₁ := by
    have hnn_term : ∀ i : Fin n₁, 0 ≤ E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d)) := fun i =>
      Set.indicator_nonneg (fun _ _ => integral_nonneg fun y =>
        Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _) _
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun i _ => hnn_term i)), Finset.mul_sum]
    have hfilt : (∑ i : Fin n₁, (N : ℝ) * E₁.indicator (fun a =>
          ∫ y : S d, E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
          (R • (pts₁ i : Amb d))) =
        ∑ i ∈ I₁, (N : ℝ) * ∫ y : S d, E₂.indicator (fun b => shortRieszK s (R • (pts₁ i : Amb d) - b))
          (R • (y : Amb d)) ∂(sigma d) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I₁
      · have hi1 := (Finset.mem_filter.mp hi).2
        simp only [hi1, and_self, ite_true, Set.indicator_of_mem hi1.1]
      · have hnot : ¬(R • (pts₁ i : Amb d) ∈ E₁ ∧ ∃ y : S d, R • (y : Amb d) ∈ E₂ ∧
            ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
        by_cases hi1 : R • (pts₁ i : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem hi1]
          have hzero : (fun y : S d => E₂.indicator (fun b => shortRieszK s (R • (pts₁ i : Amb d) - b))
              (R • (y : Amb d))) = fun _ => 0 := by
            ext y
            by_cases hy : R • (y : Amb d) ∈ E₂
            · rw [Set.indicator_of_mem hy]
              have hgt : 2 < ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ := by
                by_contra hle; push Not at hle; exact hnot ⟨hi1, y, hy, hle⟩
              exact shortRieszK_zero_of_two_le s hgt.le
            · exact Set.indicator_of_notMem hy _
          rw [hzero, integral_zero, mul_zero]
        · rw [Set.indicator_of_notMem hi1, mul_zero]
    rw [hfilt]
    have hshort_i : ∀ a : S d, Integrable (fun y : S d => shortRieszK s (R • (a : Amb d) - R • (y : Amb d))) (sigma d) := by
      intro a
      have hdom := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
        (K := fun x y => shortRieszK s (x - y))
        ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
          ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
        zero_le_one (fun x y => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 a
      simpa only [Set.indicator_univ] using hdom
    have heach : ∀ i ∈ I₁, (N : ℝ) * ∫ y : S d,
        E₂.indicator (fun b => shortRieszK s (R • (pts₁ i : Amb d) - b)) (R • (y : Amb d)) ∂(sigma d) ≤ C_int := by
      intro i _
      have hle : ∫ y : S d, E₂.indicator (fun b => shortRieszK s (R • (pts₁ i : Amb d) - b)) (R • (y : Amb d)) ∂(sigma d) ≤
          ∫ y : S d, shortRieszK s (R • (pts₁ i : Amb d) - R • (y : Amb d)) ∂(sigma d) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _)
          (hshort_i (pts₁ i)) (Eventually.of_forall fun y => by
            dsimp only
            by_cases hy : R • (y : Amb d) ∈ E₂
            · rw [Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem hy]; exact shortRieszK_nonneg s _)
      exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans (hint_bd hN (pts₁ i))
    calc ∑ i ∈ I₁, (N : ℝ) * ∫ y : S d,
          E₂.indicator (fun b => shortRieszK s (R • (pts₁ i : Amb d) - b)) (R • (y : Amb d)) ∂(sigma d)
        ≤ ∑ _i ∈ I₁, C_int := Finset.sum_le_sum heach
      _ = (I₁.card : ℝ) * C_int := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M₁ * C_int := mul_le_mul_of_nonneg_right hcard1 hC_int.le
      _ = C_int * M₁ := mul_comm _ _
  -- Term 3: `N * ∑ j, E₂.indicator (∫ E₁.indicator shortRieszK) ≤ C_int * M₂`
  have ht3 : |(N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
      ∫ y : S d, E₁.indicator (fun a => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
      (R • (pts₂ j : Amb d))| ≤ C_int * M₂ := by
    have hnn_term : ∀ j : Fin n₂, 0 ≤ E₂.indicator (fun b =>
        ∫ y : S d, E₁.indicator (fun a => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d)) := fun j =>
      Set.indicator_nonneg (fun _ _ => integral_nonneg fun y =>
        Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _) _
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun j _ => hnn_term j)), Finset.mul_sum]
    have hfilt : (∑ j : Fin n₂, (N : ℝ) * E₂.indicator (fun b =>
          ∫ y : S d, E₁.indicator (fun a => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
          (R • (pts₂ j : Amb d))) =
        ∑ j ∈ I₂, (N : ℝ) * ∫ y : S d, E₁.indicator (fun a => shortRieszK s (a - R • (pts₂ j : Amb d)))
          (R • (y : Amb d)) ∂(sigma d) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ I₂
      · have hj2 := (Finset.mem_filter.mp hj).2
        simp only [hj2, and_self, ite_true, Set.indicator_of_mem hj2.1]
      · have hnot : ¬(R • (pts₂ j : Amb d) ∈ E₂ ∧ ∃ y : S d, R • (y : Amb d) ∈ E₁ ∧
            ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
        by_cases hj2 : R • (pts₂ j : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem hj2]
          have hzero : (fun y : S d => E₁.indicator (fun a => shortRieszK s (a - R • (pts₂ j : Amb d)))
              (R • (y : Amb d))) = fun _ => 0 := by
            ext y
            by_cases hy : R • (y : Amb d) ∈ E₁
            · rw [Set.indicator_of_mem hy]
              have hgt : 2 < ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ := by
                by_contra hle; push Not at hle; exact hnot ⟨hj2, y, hy, hle⟩
              exact shortRieszK_zero_of_two_le s hgt.le
            · exact Set.indicator_of_notMem hy _
          rw [hzero, integral_zero, mul_zero]
        · rw [Set.indicator_of_notMem hj2, mul_zero]
    rw [hfilt]
    have hshort_i : ∀ a : S d, Integrable (fun y : S d => shortRieszK s (R • (a : Amb d) - R • (y : Amb d))) (sigma d) := by
      intro a
      have hdom := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
        (K := fun x y => shortRieszK s (x - y))
        ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
          ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
        zero_le_one (fun x y => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 a
      simpa only [Set.indicator_univ] using hdom
    have heach : ∀ j ∈ I₂, (N : ℝ) * ∫ y : S d,
        E₁.indicator (fun a => shortRieszK s (a - R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d) ≤ C_int := by
      intro j _
      have hle : ∫ y : S d, E₁.indicator (fun a => shortRieszK s (a - R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d) ≤
          ∫ y : S d, shortRieszK s (R • (pts₂ j : Amb d) - R • (y : Amb d)) ∂(sigma d) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _)
          (hshort_i (pts₂ j)) (Eventually.of_forall fun y => by
            dsimp only
            by_cases hy : R • (y : Amb d) ∈ E₁
            · rw [Set.indicator_of_mem hy]; unfold shortRieszK; rw [norm_sub_rev]
            · rw [Set.indicator_of_notMem hy]; exact shortRieszK_nonneg s _)
      exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans (hint_bd hN (pts₂ j))
    calc ∑ j ∈ I₂, (N : ℝ) * ∫ y : S d,
          E₁.indicator (fun a => shortRieszK s (a - R • (pts₂ j : Amb d))) (R • (y : Amb d)) ∂(sigma d)
        ≤ ∑ _j ∈ I₂, C_int := Finset.sum_le_sum heach
      _ = (I₂.card : ℝ) * C_int := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M₂ * C_int := mul_le_mul_of_nonneg_right hcard2 hC_int.le
      _ = C_int * M₂ := mul_comm _ _
  -- Term 4: `N^2 * ∫∫ E₁ E₂ shortRieszK ≤ C_int * V₁`
  have ht4 : |(N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
      E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)| ≤ C_int * V₁ := by
    have hnn : 0 ≤ (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun y₁ => integral_nonneg fun y₂ =>
        Set.indicator_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _) _)
    rw [abs_of_nonneg hnn]
    have hshort_i : ∀ a : S d, Integrable (fun y : S d => shortRieszK s (R • (a : Amb d) - R • (y : Amb d))) (sigma d) := by
      intro a
      have hdom := (integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
        (K := fun x y => shortRieszK s (x - y))
        ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
          ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
        zero_le_one (fun x y => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 a
      simpa only [Set.indicator_univ] using hdom
    have houter_le : ∀ y₁ : S d, (N : ℝ) * ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d) ≤ S₁.indicator (fun _ => C_int) y₁ := by
      intro y₁
      by_cases hy₁ : y₁ ∈ S₁
      · rw [Set.indicator_of_mem hy₁]
        have hle : ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
              (R • (y₁ : Amb d)) ∂(sigma d) ≤
            ∫ y₂ : S d, shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) ∂(sigma d) :=
          integral_mono_of_nonneg (Eventually.of_forall fun y₂ =>
              Set.indicator_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _) _)
            (hshort_i y₁) (Eventually.of_forall fun y₂ => by
              dsimp only
              rw [Set.indicator_of_mem hy₁.1]
              by_cases hy₂ : R • (y₂ : Amb d) ∈ E₂
              · rw [Set.indicator_of_mem hy₂]
              · rw [Set.indicator_of_notMem hy₂]; exact shortRieszK_nonneg s _)
        exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans (hint_bd hN y₁)
      · rw [Set.indicator_of_notMem hy₁]
        have hzero : (fun y₂ : S d => E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b))
            (R • (y₂ : Amb d))) (R • (y₁ : Amb d))) = fun _ => 0 := by
          ext y₂
          by_cases h1 : R • (y₁ : Amb d) ∈ E₁
          · rw [Set.indicator_of_mem h1]
            by_cases h2 : R • (y₂ : Amb d) ∈ E₂
            · rw [Set.indicator_of_mem h2]
              have hgt : 2 < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ := by
                by_contra hle; push Not at hle; exact hy₁ ⟨h1, y₂, h2, hle⟩
              exact shortRieszK_zero_of_two_le s hgt.le
            · exact Set.indicator_of_notMem h2 _
          · exact Set.indicator_of_notMem h1 _
        rw [hzero, integral_zero, mul_zero]
    -- Use `lintegral` via `ENNReal.ofReal` so we don't even need `MeasurableSet S₁`!
    have hprod_int := (integrable_riesz_prod_sigma (N := N) hd hN hsd hE₁ hE₂
      (K := fun x y => shortRieszK s (x - y))
      ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
      zero_le_one (fun x y => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).2.2
    have hf_int : Integrable (fun y₁ : S d => (N : ℝ) * ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d)) (sigma d) := by
      have h1 := hprod_int.integral_prod_left.const_mul (N : ℝ)
      exact h1
    have hlint : ∫⁻ y₁ : S d, ENNReal.ofReal ((N : ℝ) * ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d)) ∂(sigma d) ≤ ENNReal.ofReal C_int * sigma d S₁ := by
      have h1 : ∀ y₁ : S d, ENNReal.ofReal ((N : ℝ) * ∫ y₂ : S d,
          E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
            (R • (y₁ : Amb d)) ∂(sigma d)) ≤ S₁.indicator (fun _ => ENNReal.ofReal C_int) y₁ := fun y₁ => by
        by_cases hy₁ : y₁ ∈ S₁
        · rw [Set.indicator_of_mem hy₁]
          exact ENNReal.ofReal_le_ofReal (by simpa [Set.indicator_of_mem hy₁] using houter_le y₁)
        · rw [Set.indicator_of_notMem hy₁]
          have hle0 := houter_le y₁
          rw [Set.indicator_of_notMem hy₁] at hle0
          exact ENNReal.ofReal_eq_zero.mpr hle0 |>.le
      refine (lintegral_mono h1).trans ?_
      exact (lintegral_indicator_const_le S₁ (ENNReal.ofReal C_int))
    have hint_eq_lint : ENNReal.ofReal (∫ y₁ : S d, (N : ℝ) * ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
        ∫⁻ y₁ : S d, ENNReal.ofReal ((N : ℝ) * ∫ y₂ : S d,
          E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
            (R • (y₁ : Amb d)) ∂(sigma d)) ∂(sigma d) :=
      ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun y₁ =>
        mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun y₂ =>
          Set.indicator_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _) _))
    have htoReal : ∫ y₁ : S d, (N : ℝ) * ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) ≤ C_int * (sigma d).real S₁ := by
      have hfin : ENNReal.ofReal C_int * sigma d S₁ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have htr := ENNReal.toReal_mono hfin (hint_eq_lint.trans_le hlint)
      rw [ENNReal.toReal_ofReal (integral_nonneg fun y₁ =>
          mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun y₂ =>
            Set.indicator_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _) _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_int.le] at htr
      exact htr
    calc (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
          E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
            (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)
        = (N : ℝ) * ∫ y₁ : S d, (N : ℝ) * ∫ y₂ : S d,
            E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
              (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
            rw [integral_const_mul]; ring
      _ ≤ (N : ℝ) * (C_int * (sigma d).real S₁) := mul_le_mul_of_nonneg_left htoReal (Nat.cast_nonneg N)
      _ = C_int * ((N : ℝ) * (sigma d).real S₁) := by ring
      _ ≤ C_int * V₁ := mul_le_mul_of_nonneg_left hvol1 hC_int.le
  -- Combine the 4 terms
  unfold ptsDoubleOn; dsimp only
  calc |(∑ i : Fin n₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0) -
        (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
          ∫ y : S d, E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
          (R • (pts₁ i : Amb d)) -
        (N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
          ∫ y : S d, E₁.indicator (fun a => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
          (R • (pts₂ j : Amb d)) +
        (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
          E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
            (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)|
      ≤ C_sum * M₁ + C_int * M₁ + C_int * M₂ + C_int * V₁ := by
        have h1 := abs_add_le ((∑ i : Fin n₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0) -
          (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
            ∫ y : S d, E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
            (R • (pts₁ i : Amb d)) -
          (N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
            ∫ y : S d, E₁.indicator (fun a => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
            (R • (pts₂ j : Amb d)))
          ((N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
            E₁.indicator (fun a => E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y₂ : Amb d)))
              (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d))
        have h2 := abs_sub ((∑ i : Fin n₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0) -
          (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
            ∫ y : S d, E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
            (R • (pts₁ i : Amb d)))
          ((N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
            ∫ y : S d, E₁.indicator (fun a => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
            (R • (pts₂ j : Amb d)))
        have h3 := abs_sub (∑ i : Fin n₁, ∑ j : Fin n₂,
          if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
          then shortRieszK s (R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)) else 0)
          ((N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
            ∫ y : S d, E₂.indicator (fun b => shortRieszK s (a - b)) (R • (y : Amb d)) ∂(sigma d))
            (R • (pts₁ i : Amb d)))
        linarith
    _ ≤ (C_sum + C_int) * (M₁ + M₂ + V₁) := by nlinarith

private lemma riesz_ball_short_bound {d N n₁ n₂ : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {s c_sep C_sr C_bp : ℝ}
    (_hs_pos : 0 < s) (hc_sep : 0 < c_sep) (_hC_sr : 0 < C_sr) (hC_bp : 0 < C_bp)
    {E₁ E₂ : Set (Amb d)} (hE₁_m : MeasurableSet E₁) (hE₂_m : MeasurableSet E₂)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hE₁_sub : E₁ ⊆ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)
    (hE₂_sub : E₂ ⊆ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)
    (hsep₁ : ∀ i j : Fin n₁, i ≠ j →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) ∈ E₁ →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ j : Amb d) ∈ E₁ →
      c_sep ≤ ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ j : Amb d)‖)
    (hsep₂ : ∀ i j : Fin n₂, i ≠ j →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ i : Amb d) ∈ E₂ →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d) ∈ E₂ →
      c_sep ≤ ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ i : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d)‖)
    (hsep₁₂ : ∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) ∈ E₁ →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d) ∈ E₂ →
      c_sep ≤ ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d)‖)
    (hsr_bd : ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
      {E₁ E₂ : Set (Amb d)} (_ : MeasurableSet E₁) (_ : MeasurableSet E₂)
      {M₁ M₂ V₁ : ℝ} (_ : 0 ≤ M₁) (_ : 0 ≤ M₂) (_ : 0 ≤ V₁),
      let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ →
        c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
      (∀ (i : Fin n₁) (j : Fin n₂), pts₁ i ≠ pts₂ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ →
        c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
      ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁ ∧
        ∃ y : S d, R • (y : Amb d) ∈ E₂ ∧ ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2)).card : ℝ) ≤ M₁ →
      ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂ ∧
        ∃ y : S d, R • (y : Amb d) ∈ E₁ ∧ ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2)).card : ℝ) ≤ M₂ →
      (N : ℝ) * (sigma d).real {y₁ : S d | R • (y₁ : Amb d) ∈ E₁ ∧
        ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2} ≤ V₁ →
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤
        C_sr * (M₁ + M₂ + V₁))
    (hbp : ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
      {R W r : ℝ} (_ : 0 < R) (_ : 0 < W) (_ : W ≤ Part4aEqualAreaAndDiv.c_ea d * R)
      (_ : 0 < r) (_ : r ≤ 4 * W) (A : Finset (S d)),
      (∀ a ∈ A, R • (a : Amb d) ∈ eaBall d z U R W) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖) →
      (A.card : ℝ) ≤ C_bp * (W / r) ^ d) :
    let r_c : ℝ := min c_sep 1
    let C_vol : ℝ := (sphereArea d)⁻¹ * volume.real (Metric.closedBall (0 : Ed d) 1)
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤
      (C_sr * (2 * (C_bp * (1 / r_c) ^ d) + C_vol)) * W ^ d := by
  intro r_c C_vol
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hrc_pos : 0 < r_c := lt_min hc_sep one_pos
  have hC_vol_pos : 0 < C_vol := mul_pos (inv_pos.mpr (sphereArea_pos d)) (volume_real_unit_closedBall_ed_pos d)
  have hpack_pts : ∀ {n : ℕ} (pts : Fin n → S d) (E : Set (Amb d)),
      E ⊆ eaBall d z U R W →
      (∀ i j : Fin n, i ≠ j → R • (pts i : Amb d) ∈ E → R • (pts j : Amb d) ∈ E →
        c_sep ≤ ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) →
      ((Finset.univ.filter (fun i : Fin n => R • (pts i : Amb d) ∈ E)).card : ℝ) ≤
        (C_bp * (1 / r_c) ^ d) * W ^ d := by
    intro n pts E hsub hsep
    set F : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => R • (pts i : Amb d) ∈ E)
    have hF_inj : Set.InjOn pts (F : Set (Fin n)) := by
      intro i hi j hj hij
      by_contra hne
      have hs := hsep i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      rw [hij, sub_self, norm_zero] at hs; linarith
    have hcard_eq : F.card = (F.image pts).card := (Finset.card_image_of_injOn hF_inj).symm
    rw [hcard_eq]
    have hpk := hbp hz hUz hR_pos hW_pos hW_lt_cea.le hrc_pos (by linarith [min_le_right c_sep (1 : ℝ)])
      (F.image pts)
      (fun a ha => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact hsub (Finset.mem_filter.mp hi).2)
      (fun a ha b hb hab => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hij : i ≠ j := fun h => hab (congr_arg pts h)
        exact (min_le_left c_sep 1).trans (hsep i j hij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))
    refine hpk.trans_eq ?_
    rw [div_eq_mul_inv, mul_pow, one_div]; ring
  have hvol_le : (N : ℝ) * (sigma d).real {y₁ : S d | R • (y₁ : Amb d) ∈ E₁ ∧
      ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2} ≤ C_vol * W ^ d := by
    have hsub_s : {y₁ : S d | R • (y₁ : Amb d) ∈ E₁ ∧
        ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ 2} ⊆
        {y : S d | R • (y : Amb d) ∈ eaBall d z U R W} := fun y hy => hE₁_sub hy.1
    have hmono := measureReal_mono hsub_s (measure_ne_top (sigma d) _)
    exact (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg N)).trans_eq
      (eaBall_N_sigma_real hd hN hz hUz hW_pos.le hW_lt_cea)
  have hc1 : ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁ ∧
      ∃ y : S d, R • (y : Amb d) ∈ E₂ ∧ ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2)).card : ℝ) ≤
      (C_bp * (1 / r_c) ^ d) * W ^ d := by
    have hsub_f : Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁ ∧
        ∃ y : S d, R • (y : Amb d) ∈ E₂ ∧ ‖R • (pts₁ i : Amb d) - R • (y : Amb d)‖ ≤ 2) ⊆
        Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub_f)).trans (hpack_pts pts₁ E₁ hE₁_sub hsep₁)
  have hc2 : ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂ ∧
      ∃ y : S d, R • (y : Amb d) ∈ E₁ ∧ ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2)).card : ℝ) ≤
      (C_bp * (1 / r_c) ^ d) * W ^ d := by
    have hsub_f : Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂ ∧
        ∃ y : S d, R • (y : Amb d) ∈ E₁ ∧ ‖R • (y : Amb d) - R • (pts₂ j : Amb d)‖ ≤ 2) ⊆
        Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub_f)).trans (hpack_pts pts₂ E₂ hE₂_sub hsep₂)
  exact (hsr_bd hN hE₁_m hE₂_m
    (M₁ := (C_bp * (1 / r_c) ^ d) * W ^ d) (M₂ := (C_bp * (1 / r_c) ^ d) * W ^ d) (V₁ := C_vol * W ^ d)
    (by positivity) (by positivity) (by positivity) hsep₂ hsep₁₂ hc1 hc2 hvol_le).trans_eq (by ring)

private lemma riesz_ball_single_shell_bound {d N n₁ n₂ m : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {s p C₁ C₂ C_sh C_rsh C_bp : ℝ}
    (hp_pos : 0 < p) (ha_pos : 0 < 2 * p - ((d : ℝ) - s))
    (hC_sh : 1 ≤ C_sh) (hC_rsh : 1 ≤ C_rsh) (hC_bp : 0 < C_bp)
    {E₁ E₂ : Set (Amb d)} (hE₁ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
    (hE₂ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (h256W : 256 * W ≤ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (hE₁_sub : E₁ ⊆ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)
    (hsh : ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
      {p C₁ C₂ : ℝ} (_ : 0 ≤ p) {E₁ E₂ : Set (Amb d)}
      (_ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
      (_ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
      {r M_H N_net : ℝ}
      (_ : 1 ≤ r) (_ : 8 * r ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
      (_ : 0 ≤ M_H) (_ : 0 ≤ N_net)
      {H : Amb d → ℝ}
      (_ : ContDiff ℝ ((2 * m : ℕ) : ℕ) H)
      (_ : H 0 = 0)
      (_ : ∀ w : Amb d, 2 * r < ‖w‖ → H w = 0)
      (_ : ∀ k ≤ 2 * m, ∀ w : Amb d, ‖iteratedFDeriv ℝ k H w‖ ≤ M_H * r ^ (-(k : ℝ))),
      let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      let E_act : Set (S d) := {y : S d | R • (y : Amb d) ∈ E₁ ∧
        ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * r}
      (∀ A : Finset (S d), (∀ a ∈ A, a ∈ E_act) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
        (A.card : ℝ) ≤ N_net) →
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => H (a - b))| ≤
        C_sh * C₁ * C₂ * M_H * N_net * r ^ (2 * ((d : ℝ) - p)))
    (hrsh : ∀ {r : ℝ}, 0 < r → ∀ j ≤ 2 * m, ∀ w : Amb d,
      ‖iteratedFDeriv ℝ j (rieszShellK (d := d) s r) w‖ ≤ C_rsh * r ^ (-s) * r ^ (-(j : ℝ)))
    (hbp : ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
      {R W r : ℝ} (_ : 0 < R) (_ : 0 < W) (_ : W ≤ Part4aEqualAreaAndDiv.c_ea d * R)
      (_ : 0 < r) (_ : r ≤ 4 * W) (A : Finset (S d)),
      (∀ a ∈ A, R • (a : Amb d) ∈ eaBall d z U R W) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖) →
      (A.card : ℝ) ≤ C_bp * (W / r) ^ d)
    {k : ℕ} (hkM : k < dyadicN W) :
    |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| ≤
      (C_sh * C_rsh * (max C_bp ((32 : ℝ) ^ d)) * C₁ * C₂ * W ^ d) * ((2 : ℝ) ^ k) ^ (-(2 * p - ((d : ℝ) - s))) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have h2M_le : (2 : ℝ) ^ (dyadicN W) ≤ 32 * W := dyadicN_le hW1
  set rk : ℝ := (2 : ℝ) ^ (k + 1)
  have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
  have hrk_pos : 0 < rk := by linarith
  have hrk_le : rk ≤ 32 * W := (pow_le_pow_right₀ (by norm_num) hkM).trans h2M_le
  have h8rk3R : 8 * rk ≤ 3 * R := by linarith
  have hnet : ∀ A : Finset (S d),
      (∀ a ∈ A, R • (a : Amb d) ∈ E₁ ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (a : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
      (A.card : ℝ) ≤ (max C_bp ((32 : ℝ) ^ d)) * (W / rk) ^ d := by
    intro A hAm hAs
    by_cases hr4W : rk ≤ 4 * W
    · have hpk := hbp hz hUz hR_pos hW_pos hW_lt_cea.le hrk_pos hr4W A
        (fun a ha => hE₁_sub (hAm a ha).1)
        (fun a ha b hb hab => by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
          have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
          rwa [mul_div_cancel₀ _ hR_pos.ne'] at hs)
      exact hpk.trans (mul_le_mul_of_nonneg_right (le_max_left C_bp ((32 : ℝ) ^ d)) (by positivity))
    · push Not at hr4W
      have hcard1 : A.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hab
        have ha' := hE₁_sub (hAm a ha).1; have hb' := hE₁_sub (hAm b hb).1
        rw [eaBall_eq_ellipsoidCut_zero] at ha' hb'
        have hda := ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 ha'
        have hdb := ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 hb'
        have htri := norm_sub_le (R • (a : Amb d) - R • z) (R • (b : Amb d) - R • z)
        have hsub : R • (a : Amb d) - R • z - (R • (b : Amb d) - R • z) = R • (a : Amb d) - R • (b : Amb d) := by abel
        rw [hsub] at htri
        have hs := mul_le_mul_of_nonneg_left (hAs a ha b hb hab) hR_pos.le
        rw [mul_div_cancel₀ _ hR_pos.ne'] at hs
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at htri
        linarith
      have h1 : (A.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ d * (W / rk) ^ d := by
        rw [← mul_pow]; refine one_le_pow₀ ?_; rw [mul_div_assoc', le_div_iff₀ hrk_pos]; linarith
      exact h1.trans (h32.trans (mul_le_mul_of_nonneg_right (le_max_right C_bp ((32 : ℝ) ^ d)) (by positivity)))
  have hsh_k := hsh hN hp_pos.le hE₁ hE₂
    (r := rk) (M_H := C_rsh * rk ^ (-s)) (N_net := (max C_bp ((32 : ℝ) ^ d)) * (W / rk) ^ d)
    hrk1 h8rk3R (by positivity) (by positivity)
    ((rieszShellK_contDiff hrk_pos).of_le (WithTop.coe_le_coe.mpr le_top)) (rieszShellK_zero s rk)
    (fun w hw => rieszShellK_supp hrk_pos (Or.inr hw.le))
    (fun l hl w => hrsh hrk_pos l hl w) hnet
  have hrk_pow_le : rk ^ (-a_exp) ≤ ((2 : ℝ) ^ k) ^ (-a_exp) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by linarith)
  have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
  refine hsh_k.trans ?_
  rw [div_pow, ← Real.rpow_natCast rk d]
  have hexp : rk ^ (-s) * (rk ^ (d : ℝ))⁻¹ * rk ^ (2 * ((d : ℝ) - p)) = rk ^ (-a_exp) := by
    rw [← Real.rpow_neg hrk_pos.le, ← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
    congr 1; dsimp only [a_exp]; ring
  calc C_sh * C₁ * C₂ * (C_rsh * rk ^ (-s)) *
        (max C_bp ((32 : ℝ) ^ d) * (W ^ d / rk ^ (d : ℝ))) * rk ^ (2 * ((d : ℝ) - p))
      = (C_sh * C_rsh * max C_bp ((32 : ℝ) ^ d) * C₁ * C₂ * W ^ d) *
        (rk ^ (-s) * (rk ^ (d : ℝ))⁻¹ * rk ^ (2 * ((d : ℝ) - p))) := by
        rw [div_eq_mul_inv]; ring
    _ = (C_sh * C_rsh * max C_bp ((32 : ℝ) ^ d) * C₁ * C₂ * W ^ d) * rk ^ (-a_exp) := by rw [hexp]
    _ ≤ (C_sh * C_rsh * max C_bp ((32 : ℝ) ^ d) * C₁ * C₂ * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) :=
        mul_le_mul_of_nonneg_left hrk_pow_le (by positivity)

/-- Full-ball Riesz `(S4)` bound: `|ptsDoubleOn ... E₁ E₂ (fun a b => ‖a - b‖ ^ (-s))| ≤ C * (C₁ * C₂ + 1) * W ^ d`. -/
theorem ptsDoubleOn_riesz_ball_bound {d : ℕ} (hd : 2 ≤ d) {s p c_sep : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p) (hc_sep : 0 < c_sep) (m : ℕ) :
    ∃ C_ball : ℝ, 0 < C_ball ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        E₁ ⊆ eaBall d z U R W → E₂ ⊆ eaBall d z U R W →
        (∀ i j : Fin n₁, i ≠ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₁ j : Amb d) ∈ E₁ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        (∀ i : Fin n₁, ∀ j : Fin n₂, pts₁ i ≠ pts₂ j →
          R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
        HasClippedCount d N n₁ pts₁ p m C₁ E₁ →
        HasClippedCount d N n₂ pts₂ p m C₂ E₂ →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ‖a - b‖ ^ (-s))| ≤
          C_ball * (C₁ * C₂ + 1) * W ^ d := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_pos : 0 < (d : ℝ) - s := by linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by linarith
  obtain ⟨C_sr, hC_sr, hsr_bd⟩ := ptsDoubleOn_shortRiesz_bound hd hs_pos hsd hc_sep
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  obtain ⟨C_rsh, hC_rsh, hrsh⟩ := rieszShellK_iteratedFDeriv_bound (d := d) s (2 * m)
  obtain ⟨C_sh, hC_sh, hsh⟩ := ptsDoubleOn_conv_shell_bound hd m
  set C_dy : ℝ := (1 - (2 : ℝ) ^ (-a_exp))⁻¹
  have hC_dy : 0 < C_dy := inv_pos.mpr (by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -a_exp < 0)])
  have hdy := dyadic_sum_rpow_neg (show -a_exp < 0 by linarith)
  set r_c : ℝ := min c_sep 1
  have hrc_pos : 0 < r_c := lt_min hc_sep one_pos
  set C_vol : ℝ := (sphereArea d)⁻¹ * volume.real (Metric.closedBall (0 : Ed d) 1)
  have hC_vol_pos : 0 < C_vol := mul_pos (inv_pos.mpr (sphereArea_pos d)) (volume_real_unit_closedBall_ed_pos d)
  set C_bp32 : ℝ := max C_bp ((32 : ℝ) ^ d)
  have hC_bp32_pos : 0 < C_bp32 := lt_of_lt_of_le hC_bp (le_max_left _ _)
  set C_short : ℝ := C_sr * (2 * (C_bp * (1 / r_c) ^ d) + C_vol)
  have hC_short_pos : 0 < C_short :=
    mul_pos hC_sr (add_pos (mul_pos two_pos (mul_pos hC_bp (pow_pos (one_div_pos.mpr hrc_pos) d))) hC_vol_pos)
  set C_shells : ℝ := C_sh * C_rsh * C_bp32 * C_dy
  have hC_shells_pos : 0 < C_shells :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hC_bp32_pos) hC_dy
  set C_ball : ℝ := max C_short C_shells
  have hC_ball_pos : 0 < C_ball := lt_of_lt_of_le hC_short_pos (le_max_left _ _)
  refine ⟨C_ball, hC_ball_pos, fun {N n₁ n₂} hN {pts₁ pts₂ C₁ C₂ E₁ E₂} {z} hz {U} hUz {W} hW1 hWR => ?_⟩
  intro R hE₁_sub hE₂_sub hsep₁ hsep₂ hsep₁₂ hE₁ hE₂
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
    have h1 : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R := hWR
    have h2 : (Part4aEqualAreaAndDiv.c_ea' d / 32) * R < Part4aEqualAreaAndDiv.c_ea' d * R :=
      mul_lt_mul_of_pos_right (by linarith) hR_pos
    have h3 : Part4aEqualAreaAndDiv.c_ea' d * R ≤ Part4aEqualAreaAndDiv.c_ea d * R :=
      mul_le_mul_of_nonneg_right hc'_le_cea hR_pos.le
    linarith
  have h256W : 256 * W ≤ R := by
    have h1 : W ≤ (1 / 8 / 32) * R := hWR.trans (mul_le_mul_of_nonneg_right (by linarith) hR_pos.le)
    linarith
  set M : ℕ := dyadicN W
  have h4W_le : 4 * W ≤ (2 : ℝ) ^ M := dyadicN_ge hW1
  have hcongr_tele : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ‖a - b‖ ^ (-s)) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
        (fun a b => shortRieszK s (a - b) + ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) := by
    refine ptsDoubleOn_congr (fun y₁ y₂ hy₁ hy₂ _ => ?_) hd
    have hd1 : ‖R • (y₁ : Amb d) - R • z‖ ≤ 2 * W := by
      have h1 := hE₁_sub hy₁
      rw [eaBall_eq_ellipsoidCut_zero] at h1
      exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 h1
    have hd2 : ‖R • (y₂ : Amb d) - R • z‖ ≤ 2 * W := by
      have h2 := hE₂_sub hy₂
      rw [eaBall_eq_ellipsoidCut_zero] at h2
      exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 h2
    have hdist : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ (2 : ℝ) ^ M := by
      have htri := norm_sub_le (R • (y₁ : Amb d) - R • z) (R • (y₂ : Amb d) - R • z)
      have hsub : R • (y₁ : Amb d) - R • z - (R • (y₂ : Amb d) - R • z) =
          R • (y₁ : Amb d) - R • (y₂ : Amb d) := by abel
      rw [hsub] at htri; linarith
    exact riesz_telescoping hdist
  have hshort_int := integrable_riesz_prod_sigma (N := N) hd hN hsd hE₁.1 hE₂.1
    (K := fun a b => shortRieszK s (a - b))
    ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
    zero_le_one (fun a b => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)
  have hshells_cont : Continuous (Function.uncurry fun a b : Amb d =>
      ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) := by
    have heq : (Function.uncurry fun a b : Amb d => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) =
        fun p => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (p.1 - p.2) := rfl
    rw [heq]
    exact continuous_finsetSum _ fun k _ =>
      (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_fst.sub continuous_snd)
  have hshells_int := integrable_cont_prod_sigma (N := N) hE₁.1 hE₂.1 hshells_cont
  have hsplit : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ‖a - b‖ ^ (-s)) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) +
      ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
        (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)) :=
    hcongr_tele.trans <|
      (ptsDoubleOn_add
        (K₁ := fun a b => shortRieszK s (a - b))
        (K₂ := fun a b => ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))
        (fun i => hshort_int.1 (pts₁ i)) (fun i => hshells_int.1 (pts₁ i))
        (fun j => hshort_int.2.1 (pts₂ j)) (fun j => hshells_int.2.1 (pts₂ j))
        hshort_int.2.2 hshells_int.2.2).trans <|
      congr_arg (ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) + ·) <|
        ptsDoubleOn_finset_sum_cont hE₁.1 hE₂.1 (Finset.range M)
          (fun k a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))
          (fun k _ => (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_fst.sub continuous_snd))
  rw [hsplit]
  have hshort_bd := riesz_ball_short_bound hd hN hs_pos hc_sep hC_sr hC_bp hE₁.1 hE₂.1 hz hUz hW1 hW_lt_cea
    hE₁_sub hE₂_sub hsep₁ hsep₂ hsep₁₂ hsr_bd hbp
  have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
  have hWd_nn : 0 ≤ W ^ d := pow_nonneg hW_pos.le d
  have hcoeff_nn : 0 ≤ C_sh * C_rsh * C_bp32 * C₁ * C₂ * W ^ d :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hC_bp32_pos.le) hC1) hC2) hWd_nn
  have hshells_bd : |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
      (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| ≤ C_shells * C₁ * C₂ * W ^ d := by
    calc |∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
            (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))|
        ≤ ∑ k ∈ Finset.range M, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
            (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range M,
            (C_sh * C_rsh * C_bp32 * C₁ * C₂ * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) :=
          Finset.sum_le_sum fun k hk =>
            riesz_ball_single_shell_bound hd hN hp_pos ha_pos hC_sh hC_rsh hC_bp hE₁ hE₂
              hz hUz hW1 hW_lt_cea h256W hE₁_sub hsh hrsh hbp (Finset.mem_range.mp hk)
      _ = (C_sh * C_rsh * C_bp32 * C₁ * C₂ * W ^ d) *
            ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (-a_exp) := by rw [← Finset.mul_sum]
      _ ≤ (C_sh * C_rsh * C_bp32 * C₁ * C₂ * W ^ d) * C_dy :=
          mul_le_mul_of_nonneg_left (hdy M) hcoeff_nn
      _ = C_shells * C₁ * C₂ * W ^ d := by dsimp only [C_shells]; ring
  have h1 : C_short * W ^ d ≤ C_ball * W ^ d :=
    mul_le_mul_of_nonneg_right (le_max_left C_short C_shells) hWd_nn
  have h2 : C_shells * C₁ * C₂ * W ^ d ≤ C_ball * C₁ * C₂ * W ^ d := by
    have h := mul_le_mul_of_nonneg_right (le_max_right C_short C_shells) (mul_nonneg (mul_nonneg hC1 hC2) hWd_nn)
    linarith
  have htri := abs_add_le
    (ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)))
    (∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b)))
  have hshort_bd' : |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b))| ≤ C_short * W ^ d := hshort_bd
  calc |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => shortRieszK s (a - b)) +
        ∑ k ∈ Finset.range M, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂
          (fun a b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (a - b))|
      ≤ C_short * W ^ d + C_shells * C₁ * C₂ * W ^ d := by linarith
    _ ≤ C_ball * W ^ d + C_ball * C₁ * C₂ * W ^ d := by linarith
    _ = C_ball * (C₁ * C₂ + 1) * W ^ d := by ring

/-- Single-point dyadic shells potential bound: works for EVERY `a : S d` (zero separation needed!). -/
theorem ptsEvalOn_riesz_shells_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p) (m : ℕ) :
    ∃ C_sh_pot : ℝ, 0 < C_sh_pot ∧
      ∀ {N n : ℕ} (_ : 2 ≤ N) {pts : Fin n → S d} {C_E : ℝ} {E : Set (Amb d)}
        (_ : HasClippedCount d N n pts p m C_E E)
        {W : ℝ} (_ : 1 ≤ W) (_ : 64 * W ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (a : S d),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        |ptsEvalOn d N n pts E (fun b => ∑ k ∈ Finset.range (dyadicN W),
            rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b))| ≤
          C_sh_pot * C_E * logFactor p ((d : ℝ) - s) W := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set α : ℝ := (d : ℝ) - s
  have hα_pos : 0 < α := by linarith
  have hp_pos : 0 < p := by linarith
  obtain ⟨C_rsh, hC_rsh, hrsh⟩ := rieszShellK_iteratedFDeriv_bound (d := d) s m
  have hlog_sum : ∃ C_ls : ℝ, 0 < C_ls ∧ ∀ W : ℝ, 1 ≤ W →
      ∑ k ∈ Finset.range (dyadicN W), ((2 : ℝ) ^ k) ^ (α - p) ≤ C_ls * logFactor p α W := by
    by_cases hpeq : p = α
    · refine ⟨6, by norm_num, fun W hW => ?_⟩
      have hzero : α - p = 0 := by linarith
      simp only [hzero, Real.rpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      unfold logFactor; simp only [hpeq, ite_true]
      exact dyadicN_le_log hW
    · have hneg : α - p < 0 := lt_of_le_of_ne (by linarith) (fun h => hpeq (by linarith))
      set C_dy : ℝ := (1 - (2 : ℝ) ^ (α - p))⁻¹
      have hC_dy : 0 < C_dy := inv_pos.mpr (by
        linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg])
      refine ⟨C_dy, hC_dy, fun W _ => ?_⟩
      unfold logFactor; simp only [hpeq, ite_false, mul_one]
      exact dyadic_sum_rpow_neg hneg (dyadicN W)
  obtain ⟨C_ls, hC_ls, hls⟩ := hlog_sum
  set C_sh_pot : ℝ := C_rsh * (2 ^ m : ℝ) * (2 : ℝ) ^ ((d : ℝ) - p) * C_ls
  refine ⟨C_sh_pot, by positivity, fun {N n} hN {pts C_E E} hE {W} hW1 h64W a => ?_⟩
  intro R
  have hR_pos : 0 < R := scaleR_pos hN
  have hRa_norm : ‖R • (a : Amb d)‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
      show ‖(a : Amb d)‖ = 1 by simp, mul_one]
  set M : ℕ := dyadicN W
  have h2M_le : (2 : ℝ) ^ M ≤ 32 * W := dyadicN_le hW1
  rw [ptsEvalOn_finset_sum (Finset.range M) (fun k b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b))
    (fun k _ => integrable_ite_sigma (N := N) hE.1
      ((rieszShellK_contDiff (by positivity)).continuous.comp (continuous_const.sub continuous_id)))]
  have hterm : ∀ k ∈ Finset.range M,
      |ptsEvalOn d N n pts E (fun b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b))| ≤
        (C_E * C_rsh * (2 ^ m : ℝ) * (2 : ℝ) ^ ((d : ℝ) - p)) * ((2 : ℝ) ^ k) ^ (α - p) := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp hk
    set rk : ℝ := (2 : ℝ) ^ (k + 1)
    have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
    have hrk_pos : 0 < rk := by linarith
    have h2rk_le : 2 * rk ≤ 64 * W := by
      have hrk_le : rk ≤ 32 * W := (pow_le_pow_right₀ (by norm_num) hkM).trans h2M_le
      linarith
    have hcd : ContDiff ℝ (m : ℕ) (fun b => rieszShellK s rk (R • (a : Amb d) - b)) :=
      ((rieszShellK_contDiff hrk_pos).of_le (by simp)).comp (contDiff_const.sub contDiff_id)
    have hsupp : ∀ b : Amb d, 2 * rk < ‖b - R • (a : Amb d)‖ →
        rieszShellK s rk (R • (a : Amb d) - b) = 0 := fun b hb =>
      rieszShellK_supp hrk_pos (Or.inr (by rw [norm_sub_rev]; exact hb.le))
    have hbd : ∀ j ≤ m, ∀ b : Amb d,
        ‖iteratedFDeriv ℝ j (fun b' => rieszShellK s rk (R • (a : Amb d) - b')) b‖ ≤
          (C_rsh * (2 ^ m : ℝ) * rk ^ (-s)) * (2 * rk) ^ (-(j : ℝ)) := by
      intro j hj b
      have hsub_eq : ‖iteratedFDeriv ℝ j (fun b' => rieszShellK s rk (R • (a : Amb d) - b')) b‖ =
          ‖iteratedFDeriv ℝ j (rieszShellK s rk) (R • (a : Amb d) - b)‖ := by
        have h1 : (fun b' => rieszShellK s rk (R • (a : Amb d) - b')) =
            fun b' => (fun w => rieszShellK s rk (R • (a : Amb d) + w)) ((-1 : ℝ) • b') := by
          ext b'; simp [sub_eq_add_neg]
        rw [h1]
        have hc := congr_fun (iteratedFDeriv_comp_const_smul (i := j) (-1 : ℝ)
          (((rieszShellK_contDiff (s := s) hrk_pos).comp ((contDiff_const (c := R • (a : Amb d))).add contDiff_id)).of_le (by simp))) b
        have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) j (R • (a : Amb d)) ((-1 : ℝ) • b)
          (f := rieszShellK s rk)
        have hcomp : iteratedFDeriv ℝ j (fun b' => rieszShellK s rk (R • (a : Amb d) + (-1 : ℝ) • b')) b =
            (-1 : ℝ) ^ j • iteratedFDeriv ℝ j (rieszShellK s rk) (R • (a : Amb d) - b) := by
          simpa [sub_eq_add_neg] using hc.trans (congr_arg ((-1 : ℝ) ^ j • ·) hadd)
        rw [hcomp, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [hsub_eq]
      have h1 := hrsh hrk_pos j hj (R • (a : Amb d) - b)
      have h2 : rk ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (2 * rk) ^ (-(j : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hrk_pos.le, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
      have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ m : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
      rw [h2] at h1
      exact h1.trans (by
        calc C_rsh * rk ^ (-s) * ((2 : ℝ) ^ (j : ℝ) * (2 * rk) ^ (-(j : ℝ)))
            = (C_rsh * (2 : ℝ) ^ (j : ℝ) * rk ^ (-s)) * (2 * rk) ^ (-(j : ℝ)) := by ring
          _ ≤ (C_rsh * (2 ^ m : ℝ) * rk ^ (-s)) * (2 * rk) ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2j (by positivity)) (by positivity)) (by positivity))
    have hc := hE.2.2 (R • (a : Amb d)) (2 * rk) (C_rsh * (2 ^ m : ℝ) * rk ^ (-s))
      (fun b => rieszShellK s rk (R • (a : Amb d) - b)) hRa_norm (by linarith) (by linarith)
      (by positivity) hcd hsupp hbd
    have hrk_pow_le : rk ^ (α - p) ≤ ((2 : ℝ) ^ k) ^ (α - p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by dsimp only [α]; linarith)
    have hCE := hE.2.1
    refine hc.trans ?_
    rw [Real.mul_rpow (by norm_num) hrk_pos.le]
    have hexp : rk ^ (-s) * rk ^ ((d : ℝ) - p) = rk ^ (α - p) := by
      rw [← Real.rpow_add hrk_pos]; congr 1; dsimp only [α]; ring
    calc C_E * (C_rsh * (2 ^ m : ℝ) * rk ^ (-s)) * ((2 : ℝ) ^ ((d : ℝ) - p) * rk ^ ((d : ℝ) - p))
        = (C_E * C_rsh * (2 ^ m : ℝ) * (2 : ℝ) ^ ((d : ℝ) - p)) * (rk ^ (-s) * rk ^ ((d : ℝ) - p)) := by ring
      _ = (C_E * C_rsh * (2 ^ m : ℝ) * (2 : ℝ) ^ ((d : ℝ) - p)) * rk ^ (α - p) := by rw [hexp]
      _ ≤ (C_E * C_rsh * (2 ^ m : ℝ) * (2 : ℝ) ^ ((d : ℝ) - p)) * ((2 : ℝ) ^ k) ^ (α - p) :=
          mul_le_mul_of_nonneg_left hrk_pow_le (by positivity)
  have hCE := hE.2.1
  calc |∑ k ∈ Finset.range M, ptsEvalOn d N n pts E (fun b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b))|
      ≤ ∑ k ∈ Finset.range M, |ptsEvalOn d N n pts E (fun b => rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (a : Amb d) - b))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range M, (C_E * C_rsh * (2 ^ m : ℝ) * (2 : ℝ) ^ ((d : ℝ) - p)) * ((2 : ℝ) ^ k) ^ (α - p) :=
        Finset.sum_le_sum hterm
    _ = (C_E * C_rsh * (2 ^ m : ℝ) * (2 : ℝ) ^ ((d : ℝ) - p)) *
          ∑ k ∈ Finset.range M, ((2 : ℝ) ^ k) ^ (α - p) := by rw [← Finset.mul_sum]
    _ ≤ (C_E * C_rsh * (2 ^ m : ℝ) * (2 : ℝ) ^ ((d : ℝ) - p)) * (C_ls * logFactor p α W) :=
        mul_le_mul_of_nonneg_left (hls W hW1) (by positivity)
    _ = C_sh_pot * C_E * logFactor p α W := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

