import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cDeformKernel

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

lemma ptsDoubleOn_integral_Ioc {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {F : ℝ → Amb d → Amb d → ℝ}
    (hF_cont : Continuous (fun p : ℝ × (Amb d × Amb d) => F p.1 p.2.1 p.2.2)) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b) =
      ∫ τ in Set.Ioc (0 : ℝ) 1, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (F τ) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hS_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ ((Set.univ : Set (S d)) ×ˢ (Set.univ : Set (S d)))) :=
    isCompact_Icc.prod (isCompact_univ.prod isCompact_univ)
  have hcont_S : Continuous (fun p : ℝ × S d × S d => F p.1 (R • (p.2.1 : Amb d)) (R • (p.2.2 : Amb d))) :=
    hF_cont.comp (continuous_fst.prodMk
      ((continuous_subtype_val.const_smul R |>.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.const_smul R |>.comp (continuous_snd.comp continuous_snd))))
  let zS : S d := ⟨Part4aEqualAreaAndDiv.z0 d, mem_sphere_zero_iff_norm.mpr (Part4aEqualAreaAndDiv.z0_norm d)⟩
  obtain ⟨p0, _, hp0⟩ := hS_comp.exists_isMaxOn
    ⟨(0, zS, zS), ⟨Set.left_mem_Icc.mpr zero_le_one, Set.mem_univ _, Set.mem_univ _⟩⟩ hcont_S.norm.continuousOn
  set M_F : ℝ := ‖F p0.1 (R • (p0.2.1 : Amb d)) (R • (p0.2.2 : Amb d))‖
  have hF_bd : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ y₁ y₂ : S d,
      ‖F τ (R • (y₁ : Amb d)) (R • (y₂ : Amb d))‖ ≤ M_F := fun τ hτ y₁ y₂ =>
    isMaxOn_iff.mp hp0 (τ, y₁, y₂) ⟨Set.Ioc_subset_Icc_self hτ, Set.mem_univ y₁, Set.mem_univ y₂⟩
  have hF_int_τ : ∀ a b : Amb d, Integrable (fun τ => F τ a b) μ := fun a b =>
    ((hF_cont.comp (continuous_id.prodMk (continuous_const (y := (a, b))))).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set Set.Ioc_subset_Icc_self
  have hE1_s : MeasurableSet {y : S d | R • (y : Amb d) ∈ E₁} :=
    (continuous_subtype_val.const_smul R).measurable hE₁
  have hE2_s : MeasurableSet {y : S d | R • (y : Amb d) ∈ E₂} :=
    (continuous_subtype_val.const_smul R).measurable hE₂
  have ht1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
        then ∫ τ in Set.Ioc (0 : ℝ) 1, F τ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      ∫ τ in Set.Ioc (0 : ℝ) 1, ∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
        then F τ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
      split_ifs
      · exact hF_int_τ _ _
      · exact integrable_zero _ _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => by
      split_ifs
      · exact hF_int_τ _ _
      · exact integrable_zero _ _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · simp
  have hswap1 : ∀ a : Amb d, (∫ y : S d, E₂.indicator (fun b => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b)
        (R • (y : Amb d)) ∂(sigma d)) =
      ∫ τ in Set.Ioc (0 : ℝ) 1, ∫ y : S d, E₂.indicator (F τ a) (R • (y : Amb d)) ∂(sigma d) := fun a => by
    have hpull_ind : ∀ y : S d, E₂.indicator (fun b => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b) (R • (y : Amb d)) =
        ∫ τ in Set.Ioc (0 : ℝ) 1, E₂.indicator (F τ a) (R • (y : Amb d)) := fun y => by
      by_cases hy : R • (y : Amb d) ∈ E₂
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hpull_ind]
    have hint_prod : Integrable (Function.uncurry fun (y : S d) (τ : ℝ) =>
        E₂.indicator (F τ a) (R • (y : Amb d))) ((sigma d).prod μ) := by
      have hcont_a : Continuous (fun p : S d × ℝ => F p.2 a (R • (p.1 : Amb d))) :=
        hF_cont.comp (continuous_snd.prodMk (continuous_const.prodMk (continuous_subtype_val.const_smul R |>.comp continuous_fst)))
      obtain ⟨q0, _, hq0⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMaxOn
        ⟨(zS, 0), Set.mem_univ zS, Set.left_mem_Icc.mpr zero_le_one⟩ hcont_a.norm.continuousOn
      have haesm : AEStronglyMeasurable (Function.uncurry fun (y : S d) (τ : ℝ) =>
          E₂.indicator (F τ a) (R • (y : Amb d))) ((sigma d).prod μ) := by
        refine (hcont_a.measurable.indicator (hE2_s.prod MeasurableSet.univ)).aestronglyMeasurable.congr ?_
        filter_upwards with p
        dsimp only [Function.uncurry]
        by_cases hp : R • (p.1 : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ {y : S d | R • (y : Amb d) ∈ E₂} ×ˢ Set.univ from ⟨hp, trivial⟩)]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ {y : S d | R • (y : Amb d) ∈ E₂} ×ˢ Set.univ from fun h => hp h.1)]
      refine (integrable_const ‖F q0.2 a (R • (q0.1 : Amb d))‖).mono' haesm ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
      by_cases hmem : R • (p.1 : Amb d) ∈ E₂
      · rw [Function.uncurry, Set.indicator_of_mem hmem]
        exact isMaxOn_iff.mp hq0 p ⟨Set.mem_univ _, Set.Ioc_subset_Icc_self hp⟩
      · rw [Function.uncurry, Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
    exact MeasureTheory.integral_integral_swap hint_prod
  have hswap2 : ∀ b : Amb d, (∫ y : S d, E₁.indicator (fun a => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b)
        (R • (y : Amb d)) ∂(sigma d)) =
      ∫ τ in Set.Ioc (0 : ℝ) 1, ∫ y : S d, E₁.indicator (fun a => F τ a b) (R • (y : Amb d)) ∂(sigma d) := fun b => by
    have hpull_ind : ∀ y : S d, E₁.indicator (fun a => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b) (R • (y : Amb d)) =
        ∫ τ in Set.Ioc (0 : ℝ) 1, E₁.indicator (fun a => F τ a b) (R • (y : Amb d)) := fun y => by
      by_cases hy : R • (y : Amb d) ∈ E₁
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hpull_ind]
    have hint_prod : Integrable (Function.uncurry fun (y : S d) (τ : ℝ) =>
        E₁.indicator (fun a => F τ a b) (R • (y : Amb d))) ((sigma d).prod μ) := by
      have hcont_b : Continuous (fun p : S d × ℝ => F p.2 (R • (p.1 : Amb d)) b) :=
        hF_cont.comp (continuous_snd.prodMk ((continuous_subtype_val.const_smul R |>.comp continuous_fst).prodMk continuous_const))
      obtain ⟨q0, _, hq0⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMaxOn
        ⟨(zS, 0), Set.mem_univ zS, Set.left_mem_Icc.mpr zero_le_one⟩ hcont_b.norm.continuousOn
      have haesm : AEStronglyMeasurable (Function.uncurry fun (y : S d) (τ : ℝ) =>
          E₁.indicator (fun a => F τ a b) (R • (y : Amb d))) ((sigma d).prod μ) := by
        refine (hcont_b.measurable.indicator (hE1_s.prod MeasurableSet.univ)).aestronglyMeasurable.congr ?_
        filter_upwards with p
        dsimp only [Function.uncurry]
        by_cases hp : R • (p.1 : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ {y : S d | R • (y : Amb d) ∈ E₁} ×ˢ Set.univ from ⟨hp, trivial⟩)]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ {y : S d | R • (y : Amb d) ∈ E₁} ×ˢ Set.univ from fun h => hp h.1)]
      refine (integrable_const ‖F q0.2 (R • (q0.1 : Amb d)) b‖).mono' haesm ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
      by_cases hmem : R • (p.1 : Amb d) ∈ E₁
      · rw [Function.uncurry, Set.indicator_of_mem hmem]
        exact isMaxOn_iff.mp hq0 p ⟨Set.mem_univ _, Set.Ioc_subset_Icc_self hp⟩
      · rw [Function.uncurry, Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
    exact MeasureTheory.integral_integral_swap hint_prod
  have hint_t1 : Integrable (fun τ => ∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then F τ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
      split_ifs
      · exact hF_int_τ _ _
      · exact integrable_zero _ _ _
  have hint_y1 : ∀ i : Fin n₁, Integrable (fun τ => E₁.indicator (fun a =>
      ∫ y : S d, E₂.indicator (F τ a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) μ := fun i => by
    by_cases hi : R • (pts₁ i : Amb d) ∈ E₁
    · simp_rw [Set.indicator_of_mem hi]
      have hcont : Continuous (fun p : ℝ × S d => F p.1 (R • (pts₁ i : Amb d)) (R • (p.2 : Amb d))) :=
        hF_cont.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.const_smul R |>.comp continuous_snd)))
      have haesm : AEStronglyMeasurable (Function.uncurry fun (τ : ℝ) (y : S d) =>
          E₂.indicator (F τ (R • (pts₁ i : Amb d))) (R • (y : Amb d))) (μ.prod (sigma d)) := by
        refine (hcont.measurable.indicator (MeasurableSet.univ.prod hE2_s)).aestronglyMeasurable.congr ?_
        filter_upwards with p
        dsimp only [Function.uncurry]
        by_cases hp : R • (p.2 : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Set.univ ×ˢ {y : S d | R • (y : Amb d) ∈ E₂} from ⟨trivial, hp⟩)]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ Set.univ ×ˢ {y : S d | R • (y : Amb d) ∈ E₂} from fun h => hp h.2)]
      have hint_p : Integrable (Function.uncurry fun (τ : ℝ) (y : S d) =>
          E₂.indicator (F τ (R • (pts₁ i : Amb d))) (R • (y : Amb d))) (μ.prod (sigma d)) := by
        refine (integrable_const M_F).mono' haesm ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
        by_cases hmem : R • (p.2 : Amb d) ∈ E₂
        · rw [Function.uncurry, Set.indicator_of_mem hmem]; exact hF_bd p.1 hp (pts₁ i) p.2
        · rw [Function.uncurry, Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
      exact hint_p.integral_prod_left
    · simp_rw [Set.indicator_of_notMem hi]; exact integrable_zero _ _ _
  have hint_y2 : ∀ j : Fin n₂, Integrable (fun τ => E₂.indicator (fun b =>
      ∫ y : S d, E₁.indicator (fun a => F τ a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) μ := fun j => by
    by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
    · simp_rw [Set.indicator_of_mem hj]
      have hcont : Continuous (fun p : ℝ × S d => F p.1 (R • (p.2 : Amb d)) (R • (pts₂ j : Amb d))) :=
        hF_cont.comp (continuous_fst.prodMk ((continuous_subtype_val.const_smul R |>.comp continuous_snd).prodMk continuous_const))
      have haesm : AEStronglyMeasurable (Function.uncurry fun (τ : ℝ) (y : S d) =>
          E₁.indicator (fun a => F τ a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) (μ.prod (sigma d)) := by
        refine (hcont.measurable.indicator (MeasurableSet.univ.prod hE1_s)).aestronglyMeasurable.congr ?_
        filter_upwards with p
        dsimp only [Function.uncurry]
        by_cases hp : R • (p.2 : Amb d) ∈ E₁
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Set.univ ×ˢ {y : S d | R • (y : Amb d) ∈ E₁} from ⟨trivial, hp⟩)]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ Set.univ ×ˢ {y : S d | R • (y : Amb d) ∈ E₁} from fun h => hp h.2)]
      have hint_p : Integrable (Function.uncurry fun (τ : ℝ) (y : S d) =>
          E₁.indicator (fun a => F τ a (R • (pts₂ j : Amb d))) (R • (y : Amb d))) (μ.prod (sigma d)) := by
        refine (integrable_const M_F).mono' haesm ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
        by_cases hmem : R • (p.2 : Amb d) ∈ E₁
        · rw [Function.uncurry, Set.indicator_of_mem hmem]; exact hF_bd p.1 hp p.2 (pts₂ j)
        · rw [Function.uncurry, Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _
      exact hint_p.integral_prod_left
    · simp_rw [Set.indicator_of_notMem hj]; exact integrable_zero _ _ _
  have hint_double : Integrable (Function.uncurry fun (y₁ : S d) (p : S d × ℝ) =>
      E₁.indicator (fun a => E₂.indicator (F p.2 a) (R • (p.1 : Amb d))) (R • (y₁ : Amb d)))
      ((sigma d).prod ((sigma d).prod μ)) := by
    have hcont3 : Continuous (fun q : S d × S d × ℝ => F q.2.2 (R • (q.1 : Amb d)) (R • (q.2.1 : Amb d))) :=
      hF_cont.comp ((continuous_snd.comp continuous_snd).prodMk
        ((continuous_subtype_val.const_smul R |>.comp continuous_fst).prodMk
          (continuous_subtype_val.const_smul R |>.comp (continuous_fst.comp continuous_snd))))
    have haesm : AEStronglyMeasurable (Function.uncurry fun (y₁ : S d) (p : S d × ℝ) =>
        E₁.indicator (fun a => E₂.indicator (F p.2 a) (R • (p.1 : Amb d))) (R • (y₁ : Amb d)))
        ((sigma d).prod ((sigma d).prod μ)) := by
      refine (hcont3.measurable.indicator (hE1_s.prod (hE2_s.prod MeasurableSet.univ))).aestronglyMeasurable.congr ?_
      filter_upwards with q
      dsimp only [Function.uncurry]
      by_cases h1 : R • (q.1 : Amb d) ∈ E₁
      · by_cases h2 : R • (q.2.1 : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (show q ∈ {y : S d | R • (y : Amb d) ∈ E₁} ×ˢ ({y : S d | R • (y : Amb d) ∈ E₂} ×ˢ Set.univ) from ⟨h1, h2, trivial⟩)]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (show q ∉ {y : S d | R • (y : Amb d) ∈ E₁} ×ˢ ({y : S d | R • (y : Amb d) ∈ E₂} ×ˢ Set.univ) from fun h => h2 h.2.1)]
      · rw [Set.indicator_of_notMem h1,
          Set.indicator_of_notMem (show q ∉ {y : S d | R • (y : Amb d) ∈ E₁} ×ˢ ({y : S d | R • (y : Amb d) ∈ E₂} ×ˢ Set.univ) from fun h => h1 h.1)]
    refine (integrable_const M_F).mono' haesm ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))] with q hq
    by_cases h1 : R • (q.1 : Amb d) ∈ E₁
    · by_cases h2 : R • (q.2.1 : Amb d) ∈ E₂
      · rw [Function.uncurry, Set.indicator_of_mem h1, Set.indicator_of_mem h2]; exact hF_bd q.2.2 hq q.1 q.2.1
      · rw [Function.uncurry, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, norm_zero]; exact norm_nonneg _
    · rw [Function.uncurry, Set.indicator_of_notMem h1, norm_zero]; exact norm_nonneg _
  have ht4_swap : (∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (fun b => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b)
        (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ τ in Set.Ioc (0 : ℝ) 1, ∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (F τ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    have hstep1 : ∀ y₁ : S d, (∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (fun b => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b)
          (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d)) =
        ∫ τ in Set.Ioc (0 : ℝ) 1, ∫ y₂ : S d,
          E₁.indicator (fun a => E₂.indicator (F τ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) := fun y₁ => by
      by_cases hy₁ : R • (y₁ : Amb d) ∈ E₁
      · simp_rw [Set.indicator_of_mem hy₁]; exact hswap1 (R • (y₁ : Amb d))
      · simp_rw [Set.indicator_of_notMem hy₁]; simp
    simp_rw [hstep1]
    have hint_outer : Integrable (Function.uncurry fun (y₁ : S d) (τ : ℝ) =>
        ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (F τ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d))
        ((sigma d).prod μ) := by
      have hint_t : Integrable (Function.uncurry fun (p : S d × ℝ) (y₂ : S d) =>
          E₁.indicator (fun a => E₂.indicator (F p.2 a) (R • (y₂ : Amb d))) (R • (p.1 : Amb d)))
          (((sigma d).prod μ).prod (sigma d)) := by
        have hcont_t : Continuous (fun q : (S d × ℝ) × S d => F q.1.2 (R • (q.1.1 : Amb d)) (R • (q.2 : Amb d))) :=
          hF_cont.comp ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_subtype_val.const_smul R |>.comp (continuous_fst.comp continuous_fst)).prodMk
              (continuous_subtype_val.const_smul R |>.comp continuous_snd)))
        have haesm_t : AEStronglyMeasurable (Function.uncurry fun (p : S d × ℝ) (y₂ : S d) =>
            E₁.indicator (fun a => E₂.indicator (F p.2 a) (R • (y₂ : Amb d))) (R • (p.1 : Amb d)))
            (((sigma d).prod μ).prod (sigma d)) := by
          refine (hcont_t.measurable.indicator ((hE1_s.prod MeasurableSet.univ).prod hE2_s)).aestronglyMeasurable.congr ?_
          filter_upwards with q
          dsimp only [Function.uncurry]
          by_cases h1 : R • (q.1.1 : Amb d) ∈ E₁
          · by_cases h2 : R • (q.2 : Amb d) ∈ E₂
            · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
                Set.indicator_of_mem (show q ∈ ({y : S d | R • (y : Amb d) ∈ E₁} ×ˢ Set.univ) ×ˢ {y : S d | R • (y : Amb d) ∈ E₂} from ⟨⟨h1, trivial⟩, h2⟩)]
            · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
                Set.indicator_of_notMem (show q ∉ ({y : S d | R • (y : Amb d) ∈ E₁} ×ˢ Set.univ) ×ˢ {y : S d | R • (y : Amb d) ∈ E₂} from fun h => h2 h.2)]
          · rw [Set.indicator_of_notMem h1,
              Set.indicator_of_notMem (show q ∉ ({y : S d | R • (y : Amb d) ∈ E₁} ×ˢ Set.univ) ×ˢ {y : S d | R • (y : Amb d) ∈ E₂} from fun h => h1 h.1.1)]
        refine (integrable_const M_F).mono' haesm_t ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))] with q hq
        by_cases h1 : R • (q.1.1 : Amb d) ∈ E₁
        · by_cases h2 : R • (q.2 : Amb d) ∈ E₂
          · rw [Function.uncurry, Set.indicator_of_mem h1, Set.indicator_of_mem h2]; exact hF_bd q.1.2 hq q.1.1 q.2
          · rw [Function.uncurry, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, norm_zero]; exact norm_nonneg _
        · rw [Function.uncurry, Set.indicator_of_notMem h1, norm_zero]; exact norm_nonneg _
      exact hint_t.integral_prod_left
    exact MeasureTheory.integral_integral_swap hint_outer
  have hint_t4 : Integrable (fun τ => ∫ y₁ : S d, ∫ y₂ : S d,
      E₁.indicator (fun a => E₂.indicator (F τ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) μ := by
    have hint_t : Integrable (Function.uncurry fun (τ : ℝ) (p : S d × S d) =>
        E₁.indicator (fun a => E₂.indicator (F τ a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
        (μ.prod ((sigma d).prod (sigma d))) := by
      have hcont_t : Continuous (fun q : ℝ × (S d × S d) => F q.1 (R • (q.2.1 : Amb d)) (R • (q.2.2 : Amb d))) :=
        hF_cont.comp (continuous_fst.prodMk
          ((continuous_subtype_val.const_smul R |>.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_subtype_val.const_smul R |>.comp (continuous_snd.comp continuous_snd))))
      have haesm_t : AEStronglyMeasurable (Function.uncurry fun (τ : ℝ) (p : S d × S d) =>
          E₁.indicator (fun a => E₂.indicator (F τ a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
          (μ.prod ((sigma d).prod (sigma d))) := by
        refine (hcont_t.measurable.indicator (MeasurableSet.univ.prod (hE1_s.prod hE2_s))).aestronglyMeasurable.congr ?_
        filter_upwards with q
        dsimp only [Function.uncurry]
        by_cases h1 : R • (q.2.1 : Amb d) ∈ E₁
        · by_cases h2 : R • (q.2.2 : Amb d) ∈ E₂
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
              Set.indicator_of_mem (show q ∈ Set.univ ×ˢ ({y : S d | R • (y : Amb d) ∈ E₁} ×ˢ {y : S d | R • (y : Amb d) ∈ E₂}) from ⟨trivial, h1, h2⟩)]
          · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (show q ∉ Set.univ ×ˢ ({y : S d | R • (y : Amb d) ∈ E₁} ×ˢ {y : S d | R • (y : Amb d) ∈ E₂}) from fun h => h2 h.2.2)]
        · rw [Set.indicator_of_notMem h1,
            Set.indicator_of_notMem (show q ∉ Set.univ ×ˢ ({y : S d | R • (y : Amb d) ∈ E₁} ×ˢ {y : S d | R • (y : Amb d) ∈ E₂}) from fun h => h1 h.2.1)]
      refine (integrable_const M_F).mono' haesm_t ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with q hq
      by_cases h1 : R • (q.2.1 : Amb d) ∈ E₁
      · by_cases h2 : R • (q.2.2 : Amb d) ∈ E₂
        · rw [Function.uncurry, Set.indicator_of_mem h1, Set.indicator_of_mem h2]; exact hF_bd q.1 hq q.2.1 q.2.2
        · rw [Function.uncurry, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, norm_zero]; exact norm_nonneg _
      · rw [Function.uncurry, Set.indicator_of_notMem h1, norm_zero]; exact norm_nonneg _
    have h1 := hint_t.integral_prod_left
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hsec : Integrable (Function.uncurry fun (y₁ y₂ : S d) =>
        E₁.indicator (fun a => E₂.indicator (F τ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))) ((sigma d).prod (sigma d)) := by
      have hcont2 : Continuous (fun p : S d × S d => F τ (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) :=
        hF_cont.comp (continuous_const.prodMk
          ((continuous_subtype_val.const_smul R |>.comp continuous_fst).prodMk
            (continuous_subtype_val.const_smul R |>.comp continuous_snd)))
      have haesm : AEStronglyMeasurable (Function.uncurry fun (y₁ y₂ : S d) =>
          E₁.indicator (fun a => E₂.indicator (F τ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d))) ((sigma d).prod (sigma d)) := by
        refine (hcont2.measurable.indicator (hE1_s.prod hE2_s)).aestronglyMeasurable.congr ?_
        filter_upwards with p
        dsimp only [Function.uncurry]
        by_cases h1 : R • (p.1 : Amb d) ∈ E₁
        · by_cases h2 : R • (p.2 : Amb d) ∈ E₂
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
              Set.indicator_of_mem (show p ∈ {y : S d | R • (y : Amb d) ∈ E₁} ×ˢ {y : S d | R • (y : Amb d) ∈ E₂} from ⟨h1, h2⟩)]
          · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
              Set.indicator_of_notMem (show p ∉ {y : S d | R • (y : Amb d) ∈ E₁} ×ˢ {y : S d | R • (y : Amb d) ∈ E₂} from fun h => h2 h.2)]
        · rw [Set.indicator_of_notMem h1,
            Set.indicator_of_notMem (show p ∉ {y : S d | R • (y : Amb d) ∈ E₁} ×ˢ {y : S d | R • (y : Amb d) ∈ E₂} from fun h => h1 h.1)]
      refine (integrable_const M_F).mono' haesm (Eventually.of_forall fun p => ?_)
      by_cases h1 : R • (p.1 : Amb d) ∈ E₁
      · by_cases h2 : R • (p.2 : Amb d) ∈ E₂
        · rw [Function.uncurry, Set.indicator_of_mem h1, Set.indicator_of_mem h2]; exact hF_bd τ hτ p.1 p.2
        · rw [Function.uncurry, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, norm_zero]; exact norm_nonneg _
      · rw [Function.uncurry, Set.indicator_of_notMem h1, norm_zero]; exact norm_nonneg _
    exact MeasureTheory.integral_prod _ hsec
  unfold ptsDoubleOn; dsimp only
  have ht2 : (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d,
        E₂.indicator (fun b => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d)) =
      ∫ τ in Set.Ioc (0 : ℝ) 1, (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (F τ a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d)) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint_y1 i]
    exact congrArg ((N : ℝ) * ·) (Finset.sum_congr rfl fun i _ => by
      by_cases hi : R • (pts₁ i : Amb d) ∈ E₁
      · simp_rw [Set.indicator_of_mem hi]; exact hswap1 (R • (pts₁ i : Amb d))
      · simp_rw [Set.indicator_of_notMem hi]; simp)
  have ht3 : (N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d,
        E₁.indicator (fun a => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d)) =
      ∫ τ in Set.Ioc (0 : ℝ) 1, (N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
        ∫ y : S d, E₁.indicator (fun a => F τ a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d)) := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hint_y2 j]
    exact congrArg ((N : ℝ) * ·) (Finset.sum_congr rfl fun j _ => by
      by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
      · simp_rw [Set.indicator_of_mem hj]; exact hswap2 (R • (pts₂ j : Amb d))
      · simp_rw [Set.indicator_of_notMem hj]; simp)
  have ht4 : (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a =>
        E₂.indicator (fun b => ∫ τ in Set.Ioc (0 : ℝ) 1, F τ a b) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) =
      ∫ τ in Set.Ioc (0 : ℝ) 1, (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (F τ a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    rw [integral_const_mul, ht4_swap]
  have hint_2 : Integrable (fun τ => (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
      ∫ y : S d, E₂.indicator (F τ a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) μ :=
    (integrable_finsetSum _ fun i _ => hint_y1 i).const_mul (N : ℝ)
  have hint_3 : Integrable (fun τ => (N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
      ∫ y : S d, E₁.indicator (fun a => F τ a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) μ :=
    (integrable_finsetSum _ fun j _ => hint_y2 j).const_mul (N : ℝ)
  have hint_12 : Integrable (fun τ => (∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
        then F τ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) -
      (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (F τ a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) μ :=
    hint_t1.sub hint_2
  have hint_123 : Integrable (fun τ => ((∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
        then F τ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) -
      (N : ℝ) * ∑ i : Fin n₁, E₁.indicator (fun a =>
        ∫ y : S d, E₂.indicator (F τ a) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) -
      (N : ℝ) * ∑ j : Fin n₂, E₂.indicator (fun b =>
        ∫ y : S d, E₁.indicator (fun a => F τ a b) (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) μ :=
    hint_12.sub hint_3
  rw [ht1, ht2, ht3, ht4, ← integral_sub hint_t1 hint_2, ← integral_sub hint_12 hint_3,
    ← integral_add hint_123 (hint_t4.const_mul ((N : ℝ) ^ 2))]

lemma ptsDoubleOn_smul {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} (c : ℝ) (K : Amb d → Amb d → ℝ) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => c * K a b) =
      c * ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K := by
  unfold ptsDoubleOn; dsimp only
  have h1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) ∈ E₁ ∧
          (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d) ∈ E₂
        then c * K ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d)) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d))
        else 0) =
      c * ∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) ∈ E₁ ∧
          (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d) ∈ E₂
        then K ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d)) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d))
        else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have h2 : (∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (fun b => c * K a b)
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) ∂(sigma d))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d))) =
      c * ∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K a)
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) ∂(sigma d))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) ∈ E₁
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi, mul_zero]
  have h3 : (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => c * K a b)
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) ∂(sigma d))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d))) =
      c * ∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K a b)
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) ∂(sigma d))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d) ∈ E₂
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, mul_zero]
  have h4 : (∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (fun b => c * K a b)
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d))
        ∂(sigma d) ∂(sigma d)) =
      c * ∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a)
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d))
        ∂(sigma d) ∂(sigma d) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y₂ => ?_)
    dsimp only
    by_cases h1 : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) ∈ E₁
    · by_cases h2 : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, mul_zero]
  rw [h1, h2, h3, h4]; ring

/-- Joint continuity helper for shell-localized `deformK2` integrand `F_k`. -/
private lemma deform_Fk_continuous {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R W δ rk : ℝ} (hR : 0 < R) (hW_pos : 0 < W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R) (hδ : |δ| ≤ deformDelta0 d hd) (hrk_pos : 0 < rk) :
    let clamp : ℝ → ℝ := fun τ => max 0 (min 1 τ)
    Continuous (fun p : ℝ × (Amb d × Amb d) =>
      (1 - clamp p.1) * (stressChi (‖p.2.1 - R • z‖ / (2 * W)) * stressChi (‖p.2.2 - R • z‖ / (2 * W)) *
        shellBump (‖p.2.1 - p.2.2‖ / rk) * deformK2 hd hz hUz R s (clamp p.1 * δ) p.2.1 p.2.2)) := by
  intro clamp
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_bd : ∀ τ : ℝ, |clamp τ * δ| ≤ deformDelta0 d hd := fun τ => by
    have h0 : 0 ≤ clamp τ := le_max_left _ _
    have h1 : clamp τ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_mul, abs_of_nonneg h0]
    calc clamp τ * |δ| ≤ 1 * |δ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ deformDelta0 d hd := by linarith
  have hc'_R_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : ‖p.2.1 - R • z‖ ≤ 4 * W ∧ ‖p.2.2 - R • z‖ ≤ 4 * W ∧ rk / 3 < ‖p.2.1 - p.2.2‖
  · let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
    have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = z := Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz
    have hopen_ball : ∀ x : Amb d, ‖x - R • z‖ ≤ 4 * W →
        ‖R⁻¹ • J.symm x - Part4aEqualAreaAndDiv.z0 d‖ < Part4aEqualAreaAndDiv.c_ea' d / 4 := fun x hx => by
      have heq : R⁻¹ • J.symm x - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (x - R • z) := by
        rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
          smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_lt_iff₀ hR]
      linarith only [hx, hWR, hc'_R_pos]
    have hS_o : IsOpen (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hca_v : ∀ (F_m : ℝ → Amb d → Amb d),
        ContDiffOn ℝ ∞ (fun q : ℝ × Amb d => F_m q.1 q.2)
          (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) →
        ContinuousAt (fun q : ℝ × (Amb d × Amb d) =>
          R • J (F_m (clamp q.1 * δ) (R⁻¹ • J.symm q.2.1)) - R • J (F_m (clamp q.1 * δ) (R⁻¹ • J.symm q.2.2))) p := fun F_m hFm => by
      have h1 : ∀ (proj : Amb d × Amb d → Amb d), Continuous proj → ‖proj p.2 - R • z‖ ≤ 4 * W →
          ContinuousAt (fun q : ℝ × (Amb d × Amb d) => R • J (F_m (clamp q.1 * δ) (R⁻¹ • J.symm (proj q.2)))) p := fun proj hpr hpr_le => by
        have hmem : (clamp p.1 * δ, R⁻¹ • J.symm (proj p.2)) ∈
            Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4) :=
          ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [hclamp_bd p.1, (deformDelta0_spec hd).2.1],
           by rw [Metric.mem_ball, dist_eq_norm]; exact hopen_ball _ hpr_le⟩
        have hca_m : ContinuousAt (fun q : ℝ × Amb d => F_m q.1 q.2) (clamp p.1 * δ, R⁻¹ • J.symm (proj p.2)) :=
          hFm.continuousOn.continuousAt (hS_o.mem_nhds hmem)
        have hin : Continuous (fun q : ℝ × (Amb d × Amb d) => (clamp q.1 * δ, R⁻¹ • J.symm (proj q.2))) :=
          ((hclamp_cont.comp continuous_fst).mul continuous_const).prodMk
            ((J.symm.continuous.comp (hpr.comp continuous_snd)).const_smul R⁻¹)
        have hcomp1 : ContinuousAt (fun q : ℝ × (Amb d × Amb d) => F_m (clamp q.1 * δ) (R⁻¹ • J.symm (proj q.2))) p :=
          ContinuousAt.comp (g := fun q : ℝ × Amb d => F_m q.1 q.2)
            (f := fun q : ℝ × (Amb d × Amb d) => (clamp q.1 * δ, R⁻¹ • J.symm (proj q.2))) (x := p)
            hca_m hin.continuousAt
        exact ContinuousAt.comp (g := fun v : Amb d => R • J v)
          (f := fun q : ℝ × (Amb d × Amb d) => F_m (clamp q.1 * δ) (R⁻¹ • J.symm (proj q.2))) (x := p)
          (J.continuous.const_smul R).continuousAt hcomp1
      exact (h1 Prod.fst continuous_fst hp.1).sub (h1 Prod.snd continuous_snd hp.2.1)
    have hv0_c := hca_v (modelDeformExt d hd) (modelDeformExt_contDiffOn hd)
    have hv1_c := hca_v (modelDeformD1 d hd) (modelDeformD1_contDiffOn hd)
    have hv2_c := hca_v (modelDeformD2 d hd) (modelDeformD2_contDiffOn hd)
    have hv0_pos : 0 < ‖eaDeformExt hd hz hUz R (clamp p.1 * δ) p.2.1 - eaDeformExt hd hz hUz R (clamp p.1 * δ) p.2.2‖ := by
      have h1 : ‖p.2.1 - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hp.1, hWR, hc'_R_pos]
      have h2 : ‖p.2.2 - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hp.2.1, hWR, hc'_R_pos]
      have hb := (eaDeformExt_bilip hd hz hUz hR (hclamp_bd p.1) h1 h2).1
      linarith only [hb, hp.2.2, hrk_pos]
    have hnsq_c : ContinuousAt (fun q : ℝ × (Amb d × Amb d) =>
        ‖eaDeformExt hd hz hUz R (clamp q.1 * δ) q.2.1 - eaDeformExt hd hz hUz R (clamp q.1 * δ) q.2.2‖ ^ 2) p :=
      (hv0_c.norm).pow 2
    have hK2_c : ContinuousAt (fun q : ℝ × (Amb d × Amb d) =>
        deformK2 hd hz hUz R s (clamp q.1 * δ) q.2.1 q.2.2) p :=
      ((continuousAt_const.mul (hnsq_c.rpow_const (Or.inl (sq_pos_of_pos hv0_pos).ne'))).mul ((hv0_c.inner hv1_c).pow 2)).sub
        ((continuousAt_const.mul (hnsq_c.rpow_const (Or.inl (sq_pos_of_pos hv0_pos).ne'))).mul
          ((hv1_c.inner hv1_c).add (hv0_c.inner hv2_c)))
    have hsh_c : Continuous (fun q : ℝ × (Amb d × Amb d) => shellBump (‖q.2.1 - q.2.2‖ / rk)) := by
      have heq : (fun q : ℝ × (Amb d × Amb d) => shellBump (‖q.2.1 - q.2.2‖ / rk)) =
          (fun y : Amb d => shellBump (‖y - (0 : Amb d)‖ / rk)) ∘
            fun q : ℝ × (Amb d × Amb d) => q.2.1 - q.2.2 := funext fun q => by simp
      rw [heq]
      exact (shell_bump_contDiff (0 : Amb d) rk).continuous.comp
        ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))
    have hcut_c : Continuous (fun q : ℝ × (Amb d × Amb d) =>
        (1 - clamp q.1) * (stressChi (‖q.2.1 - R • z‖ / (2 * W)) * stressChi (‖q.2.2 - R • z‖ / (2 * W)) *
          shellBump (‖q.2.1 - q.2.2‖ / rk))) :=
      (continuous_const.sub (hclamp_cont.comp continuous_fst)).mul
        ((((radial_cutoff_contDiff (R • z) (2 * W)).continuous.comp (continuous_fst.comp continuous_snd)).mul
          ((radial_cutoff_contDiff (R • z) (2 * W)).continuous.comp (continuous_snd.comp continuous_snd))).mul hsh_c)
    have heq_f : (fun q : ℝ × (Amb d × Amb d) =>
          (1 - clamp q.1) * (stressChi (‖q.2.1 - R • z‖ / (2 * W)) * stressChi (‖q.2.2 - R • z‖ / (2 * W)) *
            shellBump (‖q.2.1 - q.2.2‖ / rk) * deformK2 hd hz hUz R s (clamp q.1 * δ) q.2.1 q.2.2)) =
        fun q => ((1 - clamp q.1) * (stressChi (‖q.2.1 - R • z‖ / (2 * W)) * stressChi (‖q.2.2 - R • z‖ / (2 * W)) *
            shellBump (‖q.2.1 - q.2.2‖ / rk))) * deformK2 hd hz hUz R s (clamp q.1 * δ) q.2.1 q.2.2 :=
      funext fun q => by ring
    rw [heq_f]; exact hcut_c.continuousAt.mul hK2_c
  · push Not at hp
    have hev : (fun q : ℝ × (Amb d × Amb d) =>
        (1 - clamp q.1) * (stressChi (‖q.2.1 - R • z‖ / (2 * W)) * stressChi (‖q.2.2 - R • z‖ / (2 * W)) *
          shellBump (‖q.2.1 - q.2.2‖ / rk) * deformK2 hd hz hUz R s (clamp q.1 * δ) q.2.1 q.2.2)) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      by_cases h1 : 4 * W < ‖p.2.1 - R • z‖
      · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp ((continuous_fst.comp continuous_snd).sub continuous_const))).mem_nhds h1] with q hq
        have hq' : 4 * W < ‖q.2.1 - R • z‖ := hq
        rw [stressChi_zero_of_two_le (r := ‖q.2.1 - R • z‖ / (2 * W)) (by rw [le_div_iff₀ (by positivity)]; linarith only [hq', hW_pos]), zero_mul, zero_mul, zero_mul, mul_zero]
      · push Not at h1
        by_cases h2 : 4 * W < ‖p.2.2 - R • z‖
        · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp ((continuous_snd.comp continuous_snd).sub continuous_const))).mem_nhds h2] with q hq
          have hq' : 4 * W < ‖q.2.2 - R • z‖ := hq
          rw [stressChi_zero_of_two_le (r := ‖q.2.2 - R • z‖ / (2 * W)) (by rw [le_div_iff₀ (by positivity)]; linarith only [hq', hW_pos]), mul_zero, zero_mul, zero_mul, mul_zero]
        · push Not at h2
          have h3 : ‖p.2.1 - p.2.2‖ ≤ rk / 3 := hp h1 h2
          filter_upwards [(isOpen_lt (continuous_norm.comp ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))) continuous_const).mem_nhds (show ‖p.2.1 - p.2.2‖ < rk / 2 by linarith only [h3, hrk_pos])] with q hq
          have hq' : ‖q.2.1 - q.2.2‖ < rk / 2 := hq
          rw [shellBump_zero_of_abs_le_half (by rw [abs_of_nonneg (by positivity), div_le_iff₀ hrk_pos]; linarith only [hq']), mul_zero, zero_mul, mul_zero]
    exact continuousAt_const.congr hev.symm

/-- Continuity of `p ↦ ∫ τ in Ioc 0 1, G τ p` from joint continuity on `Icc 0 1 × closedBall q r`. -/
private lemma continuousAt_setIntegral_Ioc_of_continuousOn {X : Type*} [MetricSpace X] [ProperSpace X]
    {G : ℝ → X → ℝ} {q : X} {r : ℝ} (hr : 0 < r)
    (hG : ContinuousOn (fun w : ℝ × X => G w.1 w.2) (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall q r)) :
    ContinuousAt (fun p : X => ∫ τ in Set.Ioc (0 : ℝ) 1, G τ p) q := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall q r) :=
    isCompact_Icc.prod (isCompact_closedBall q r)
  obtain ⟨w0, _, hw0⟩ := hcomp.exists_isMaxOn
    ⟨(0, q), Set.left_mem_Icc.mpr zero_le_one, Metric.mem_closedBall_self hr.le⟩ hG.norm
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => ‖G w0.1 w0.2‖)
    ?_ ?_ (integrableOn_const (by simp)) ?_
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with p hp
    exact (hG.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ =>
      ⟨Set.Ioc_subset_Icc_self hτ, Metric.ball_subset_closedBall hp⟩).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact isMaxOn_iff.mp hw0 (τ, p) ⟨Set.Ioc_subset_Icc_self hτ, Metric.ball_subset_closedBall hp⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact (hG.comp (continuousOn_const.prodMk continuousOn_id) fun p hp =>
      ⟨Set.Ioc_subset_Icc_self hτ, Metric.ball_subset_closedBall hp⟩).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- Measurability of the indicator of a measurable subset of an open set where a function is continuous. -/
lemma measurable_indicator_of_continuousOn_isOpen {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {O S : Set X} (hO : IsOpen O) (hS : MeasurableSet S) (hSO : S ⊆ O)
    {f : X → Y} (hf : ContinuousOn f O) : Measurable (S.indicator f) := by
  rw [BorelSpace.measurable_eq (α := Y)]
  refine measurable_generateFrom fun U hU => ?_
  have hOU : IsOpen (O ∩ f ⁻¹' U) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxO, hxU⟩
    exact Filter.inter_mem (hO.mem_nhds hxO)
      ((hf.continuousAt (hO.mem_nhds hxO)).preimage_mem_nhds (hU.mem_nhds hxU))
  have hpre : S.indicator f ⁻¹' U = (S ∩ (O ∩ f ⁻¹' U)) ∪ (Sᶜ ∩ (if (0 : Y) ∈ U then Set.univ else ∅)) := by
    ext x; by_cases hx : x ∈ S
    · simp [hx, hSO hx]
    · by_cases h0 : (0 : Y) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hS.inter hOU.measurableSet).union (hS.compl.inter ?_)
  split_ifs <;> simp

/-- Measurability helper for the short-range Taylor remainder kernel on `B × B \ diag`. -/
private lemma deform_Ksh_measurable {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {R W δ : ℝ} (hR : 0 < R) (hW_pos : 0 < W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R) (hδ : |δ| ≤ deformDelta0 d hd)
    {B : Set (Amb d)} (hB_meas : MeasurableSet B) (hB_dist : ∀ y ∈ B, ‖y - R • z‖ ≤ 2 * W) :
    let clamp : ℝ → ℝ := fun τ => max 0 (min 1 τ)
    Measurable (Function.uncurry fun a b : Amb d =>
      if a ∈ B ∧ b ∈ B ∧ a ≠ b then
        stressChi ‖a - b‖ * ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deformK2 hd hz hUz R s (clamp τ * δ) a b
      else 0) := by
  intro clamp
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_bd : ∀ τ : ℝ, |clamp τ * δ| ≤ deformDelta0 d hd := fun τ => by
    have h0 : 0 ≤ clamp τ := le_max_left _ _
    have h1 : clamp τ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_mul, abs_of_nonneg h0]
    calc clamp τ * |δ| ≤ 1 * |δ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ deformDelta0 d hd := by linarith
  have hc'_R_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d * R := mul_pos (Part4aEqualAreaAndDiv.c_ea'_pos d hd) hR
  have hBne_m : MeasurableSet {q : Amb d × Amb d | q.1 ∈ B ∧ q.2 ∈ B ∧ q.1 ≠ q.2} :=
    ((hB_meas.prod hB_meas).inter (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).congr
      (by ext ⟨a, b⟩; simp [and_assoc])
  let O_dom : Set (Amb d × Amb d) := {q : Amb d × Amb d | ‖q.1 - R • z‖ < 3 * W ∧ ‖q.2 - R • z‖ < 3 * W ∧ q.1 ≠ q.2}
  have hO_open : IsOpen O_dom := by
    have hO_eq : O_dom = ({q : Amb d × Amb d | ‖q.1 - R • z‖ < 3 * W} ∩
        {q : Amb d × Amb d | ‖q.2 - R • z‖ < 3 * W}) ∩ {q : Amb d × Amb d | q.1 = q.2}ᶜ := by
      ext q; simp [O_dom, and_assoc]
    rw [hO_eq]
    exact ((isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const)) continuous_const)).inter
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  have hS_sub_O : {q : Amb d × Amb d | q.1 ∈ B ∧ q.2 ∈ B ∧ q.1 ≠ q.2} ⊆ O_dom := fun q hq =>
    ⟨by linarith only [hB_dist q.1 hq.1, hW_pos], by linarith only [hB_dist q.2 hq.2.1, hW_pos], hq.2.2⟩
  let K_rem : Amb d → Amb d → ℝ := fun a b =>
    ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deformK2 hd hz hUz R s (clamp τ * δ) a b
  have hcont_rem : ContinuousOn (fun q : Amb d × Amb d => stressChi ‖q.1 - q.2‖ * K_rem q.1 q.2) O_dom := by
    intro q hq
    have hq_dist : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq.2.2)
    have hK_ca : ContinuousAt (fun p : Amb d × Amb d =>
        ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deformK2 hd hz hUz R s (clamp τ * δ) p.1 p.2) q := by
      let ε : ℝ := min (‖q.1 - q.2‖ / 4) W
      have hε : 0 < ε := lt_min (by positivity) hW_pos
      have hball_ok : ∀ p ∈ Metric.closedBall q (ε / 2),
          ‖p.1 - R • z‖ ≤ 4 * W ∧ ‖p.2 - R • z‖ ≤ 4 * W ∧ ‖q.1 - q.2‖ / 2 ≤ ‖p.1 - p.2‖ := fun p hp => by
        have hp_d : ‖p - q‖ ≤ ε / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
        have hp1 : ‖p.1 - q.1‖ ≤ ε / 2 := (le_max_left _ _).trans hp_d
        have hp2 : ‖p.2 - q.2‖ ≤ ε / 2 := (le_max_right _ _).trans hp_d
        have hεW : ε ≤ W := min_le_right _ _
        have hεq : ε ≤ ‖q.1 - q.2‖ / 4 := min_le_left _ _
        have h1 : ‖p.1 - R • z‖ ≤ ‖p.1 - q.1‖ + ‖q.1 - R • z‖ := by
          have := norm_add_le (p.1 - q.1) (q.1 - R • z); simpa [sub_add_sub_cancel] using this
        have h2 : ‖p.2 - R • z‖ ≤ ‖p.2 - q.2‖ + ‖q.2 - R • z‖ := by
          have := norm_add_le (p.2 - q.2) (q.2 - R • z); simpa [sub_add_sub_cancel] using this
        have htri1 : ‖q.1 - q.2‖ ≤ ‖p.1 - q.1‖ + ‖p.1 - q.2‖ := by
          have := norm_add_le (q.1 - p.1) (p.1 - q.2); rw [norm_sub_rev q.1 p.1] at this; simpa [sub_add_sub_cancel] using this
        have htri2 : ‖p.1 - q.2‖ ≤ ‖p.1 - p.2‖ + ‖p.2 - q.2‖ := by
          have := norm_add_le (p.1 - p.2) (p.2 - q.2); simpa [sub_add_sub_cancel] using this
        exact ⟨by linarith only [h1, hp1, hεW, hq.1, hW_pos],
          by linarith only [h2, hp2, hεW, hq.2.1, hW_pos],
          by linarith only [htri1, htri2, hp1, hp2, hεq, hq_dist]⟩
      have hc_on : ContinuousOn (fun w : ℝ × (Amb d × Amb d) =>
          (1 - w.1) * deformK2 hd hz hUz R s (clamp w.1 * δ) w.2.1 w.2.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall q (ε / 2)) := by
        intro w hw
        have hok := hball_ok w.2 hw.2
        let J := Part4aEqualAreaAndDiv.frameIso d z hz U hUz
        have hJ_z0 : J (Part4aEqualAreaAndDiv.z0 d) = z := Part4aEqualAreaAndDiv.frameIso_apply_z0 d z hz U hUz
        have hS_o : IsOpen (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) :=
          Metric.isOpen_ball.prod Metric.isOpen_ball
        have hca_v : ∀ (F_m : ℝ → Amb d → Amb d),
            ContDiffOn ℝ ∞ (fun u : ℝ × Amb d => F_m u.1 u.2)
              (Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4)) →
            ContinuousAt (fun u : ℝ × (Amb d × Amb d) =>
              R • J (F_m (clamp u.1 * δ) (R⁻¹ • J.symm u.2.1)) - R • J (F_m (clamp u.1 * δ) (R⁻¹ • J.symm u.2.2))) w := fun F_m hFm => by
          have h1 : ∀ (proj : Amb d × Amb d → Amb d), Continuous proj → ‖proj w.2 - R • z‖ ≤ 4 * W →
              ContinuousAt (fun u : ℝ × (Amb d × Amb d) => R • J (F_m (clamp u.1 * δ) (R⁻¹ • J.symm (proj u.2)))) w := fun proj hpr hpr_le => by
            have hmem : (clamp w.1 * δ, R⁻¹ • J.symm (proj w.2)) ∈
                Metric.ball (0 : ℝ) (1 / 2) ×ˢ Metric.ball (Part4aEqualAreaAndDiv.z0 d) (Part4aEqualAreaAndDiv.c_ea' d / 4) := by
              refine ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [hclamp_bd w.1, (deformDelta0_spec hd).2.1], ?_⟩
              rw [Metric.mem_ball, dist_eq_norm]
              have heq : R⁻¹ • J.symm (proj w.2) - Part4aEqualAreaAndDiv.z0 d = R⁻¹ • J.symm (proj w.2 - R • z) := by
                rw [map_sub, map_smul, show J.symm z = Part4aEqualAreaAndDiv.z0 d by rw [← hJ_z0, J.symm_apply_apply],
                  smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
              rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), J.symm.norm_map, inv_mul_eq_div, div_lt_iff₀ hR]
              linarith only [hpr_le, hWR, hc'_R_pos]
            have hca_m : ContinuousAt (fun u : ℝ × Amb d => F_m u.1 u.2) (clamp w.1 * δ, R⁻¹ • J.symm (proj w.2)) :=
              hFm.continuousOn.continuousAt (hS_o.mem_nhds hmem)
            have hin : Continuous (fun u : ℝ × (Amb d × Amb d) => (clamp u.1 * δ, R⁻¹ • J.symm (proj u.2))) :=
              ((hclamp_cont.comp continuous_fst).mul continuous_const).prodMk
                ((J.symm.continuous.comp (hpr.comp continuous_snd)).const_smul R⁻¹)
            have hcomp1 : ContinuousAt (fun u : ℝ × (Amb d × Amb d) => F_m (clamp u.1 * δ) (R⁻¹ • J.symm (proj u.2))) w :=
              ContinuousAt.comp (g := fun u : ℝ × Amb d => F_m u.1 u.2)
                (f := fun u : ℝ × (Amb d × Amb d) => (clamp u.1 * δ, R⁻¹ • J.symm (proj u.2))) (x := w)
                hca_m hin.continuousAt
            exact ContinuousAt.comp (g := fun v : Amb d => R • J v)
              (f := fun u : ℝ × (Amb d × Amb d) => F_m (clamp u.1 * δ) (R⁻¹ • J.symm (proj u.2))) (x := w)
              (J.continuous.const_smul R).continuousAt hcomp1
          exact (h1 Prod.fst continuous_fst hok.1).sub (h1 Prod.snd continuous_snd hok.2.1)
        have hv0_c := hca_v (modelDeformExt d hd) (modelDeformExt_contDiffOn hd)
        have hv1_c := hca_v (modelDeformD1 d hd) (modelDeformD1_contDiffOn hd)
        have hv2_c := hca_v (modelDeformD2 d hd) (modelDeformD2_contDiffOn hd)
        have hv0_pos : 0 < ‖eaDeformExt hd hz hUz R (clamp w.1 * δ) w.2.1 - eaDeformExt hd hz hUz R (clamp w.1 * δ) w.2.2‖ := by
          have hw1 : ‖w.2.1 - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hok.1, hWR, hc'_R_pos]
          have hw2 : ‖w.2.2 - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith only [hok.2.1, hWR, hc'_R_pos]
          have hb := (eaDeformExt_bilip hd hz hUz hR (hclamp_bd w.1) hw1 hw2).1
          linarith only [hb, hok.2.2, hq_dist]
        have hnsq_c : ContinuousAt (fun u : ℝ × (Amb d × Amb d) =>
            ‖eaDeformExt hd hz hUz R (clamp u.1 * δ) u.2.1 - eaDeformExt hd hz hUz R (clamp u.1 * δ) u.2.2‖ ^ 2) w :=
          (hv0_c.norm).pow 2
        exact ((continuousAt_const.sub continuousAt_fst).mul
          (((continuousAt_const.mul (hnsq_c.rpow_const (Or.inl (sq_pos_of_pos hv0_pos).ne'))).mul ((hv0_c.inner hv1_c).pow 2)).sub
            ((continuousAt_const.mul (hnsq_c.rpow_const (Or.inl (sq_pos_of_pos hv0_pos).ne'))).mul
              ((hv1_c.inner hv1_c).add (hv0_c.inner hv2_c))))).continuousWithinAt
      exact continuousAt_setIntegral_Ioc_of_continuousOn (by positivity : (0 : ℝ) < ε / 2) hc_on
    exact ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).continuousWithinAt).mul hK_ca.continuousWithinAt
  have heq : Function.uncurry (fun a b : Amb d =>
        if a ∈ B ∧ b ∈ B ∧ a ≠ b then stressChi ‖a - b‖ * K_rem a b else 0) =
      Set.indicator {q : Amb d × Amb d | q.1 ∈ B ∧ q.2 ∈ B ∧ q.1 ≠ q.2}
        (fun q : Amb d × Amb d => stressChi ‖q.1 - q.2‖ * K_rem q.1 q.2) := by
    ext ⟨a, b⟩; by_cases h : a ∈ B ∧ b ∈ B ∧ a ≠ b <;> simp [h]
  rw [heq]; exact measurable_indicator_of_continuousOn_isOpen hO_open hBne_m hS_sub_O hcont_rem

/-- Second-order Taylor bound for the pushed-forward energy on `B'_δ = deformPiece (-δ)`:
`|ptsDoubleOn x x B_δ B_δ (‖Φ̃_δ a - Φ̃_δ b‖^(-s)) - localEnergy x B_δ s - δ * ptsDoubleOn x x B_δ B_δ K1| ≤ C * δ^2 * W^d`. -/
theorem deform_taylor_energy_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hp_hi : p < 1) (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_tay : ℝ, 0 < C_tay ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W δ : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : |δ| ≤ deformDelta0 d hd),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let B : Set (Amb d) := deformPiece d hd z U R W δ
        |ptsDoubleOn d N N N x x B B (fun a b =>
            ‖eaDeformExt hd hz hUz R δ a - eaDeformExt hd hz hUz R δ b‖ ^ (-s)) -
          localEnergy d N N x B s -
          δ * ptsDoubleOn d N N N x x B B (deformK1 hd z U R s)| ≤
          C_tay * δ ^ 2 * W ^ d := by
  have hs_pos : 0 < s := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_pos : 0 < (d : ℝ) - s := by linarith
  have hp_pos : 0 < p := by linarith
  set a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by linarith
  obtain ⟨C_cut, hC_cut, hcut⟩ := clipped_count_ellipsoidCut hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc 1
  obtain ⟨C_ker, hC_ker, hker⟩ := deform_kernels_shell_bounds hd hs_pos (2 * m_ord)
  obtain ⟨C_short, hC_short, hshort_bd⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_sh, hC_sh, hsh_bd⟩ := ptsDoubleOn_biv_shell_bound hd m_ord
  obtain ⟨C_bp, hC_bp, hbp⟩ := eaBall_packing_le hd
  set C_dy : ℝ := (1 - (2 : ℝ) ^ (-a_exp))⁻¹
  have hC_dy : 0 < C_dy := inv_pos.mpr (by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -a_exp < 0)])
  have hdy := dyadic_sum_rpow_neg (show -a_exp < 0 by linarith)
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set C_vol : ℝ := (sphereArea d)⁻¹ * vol1
  set C_card : ℝ := C_bp * (1 / r0) ^ d
  set C_short_tot : ℝ := C_short * C_ker * (2 * C_card + C_vol)
  set C_shell_tot : ℝ := C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * C_dy
  set C_tay : ℝ := C_short_tot + C_shell_tot
  refine ⟨C_tay, by have := sphereArea_pos d; positivity,
    fun {N x} hcfg {z} hz {U} hUz {W δ} hW1 hWR hδ => ?_⟩
  intro R B
  have hR : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hB_sub : B ⊆ eaBall d z U R W := deformPiece_subset_eaBall hd z U R W δ
  have hB_cc : HasClippedCount d N N x p m_ord C_cut B :=
    hcut hcfg hz hUz hW1 hWR (fun _ => diagExpEquiv d hd δ)
      (fun _ => diagExpEquiv_det hd δ)
      (fun _ u => diagExpEquiv_bilip hd (hδ.trans (deformDelta0_spec hd).2.1) u)
  have hB_meas : MeasurableSet B := hB_cc.1
  have hB_dist : ∀ y ∈ B, ‖y - R • z‖ ≤ 2 * W := fun y hy =>
    eaBall_dist_le hd hz hUz hR hW_le_cea (hB_sub hy)
  let K_def : Amb d → Amb d → ℝ := fun a b =>
    ‖eaDeformExt hd hz hUz R δ a - eaDeformExt hd hz hUz R δ b‖ ^ (-s)
  let K_0 : Amb d → Amb d → ℝ := fun a b => ‖a - b‖ ^ (-s)
  let K_1 : Amb d → Amb d → ℝ := deformK1 hd z U R s
  let clamp : ℝ → ℝ := fun τ => max 0 (min 1 τ)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_Ioc : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, clamp τ = τ := fun τ hτ => by
    dsimp only [clamp]; rw [min_eq_right hτ.2, max_eq_right hτ.1.le]
  have hclamp_bd : ∀ τ : ℝ, |clamp τ * δ| ≤ deformDelta0 d hd := fun τ => by
    have h0 : 0 ≤ clamp τ := le_max_left _ _
    have h1 : clamp τ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_mul, abs_of_nonneg h0]
    calc clamp τ * |δ| ≤ 1 * |δ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ deformDelta0 d hd := by linarith
  let χ_B : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (2 * W))
  let K_rem : Amb d → Amb d → ℝ := fun a b =>
    ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deformK2 hd hz hUz R s (clamp τ * δ) a b
  have hKrem_dom : ∀ a b : Amb d, ‖a - R • z‖ ≤ 4 * W → ‖b - R • z‖ ≤ 4 * W → a ≠ b →
      |K_rem a b| ≤ C_ker * ‖a - b‖ ^ (-s) := fun a b ha hb hab => by
    dsimp only [K_rem]
    have hbd : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ‖(1 - τ) * deformK2 hd hz hUz R s (clamp τ * δ) a b‖ ≤
        C_ker * ‖a - b‖ ^ (-s) := fun τ hτ => by
      have hk2 := (hker hz hUz hR hW1 hWR (hclamp_bd τ) le_rfl (by linarith)).2.2.1 a b ha hb hab |>.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hτ.2])]
      calc (1 - τ) * |deformK2 hd hz hUz R s (clamp τ * δ) a b|
          ≤ 1 * (C_ker * ‖a - b‖ ^ (-s)) := mul_le_mul (by linarith [hτ.1]) hk2 (abs_nonneg _) zero_le_one
        _ = C_ker * ‖a - b‖ ^ (-s) := one_mul _
    calc |∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deformK2 hd hz hUz R s (clamp τ * δ) a b|
        ≤ (C_ker * ‖a - b‖ ^ (-s)) * volume.real (Set.Ioc (0 : ℝ) 1) :=
          norm_setIntegral_le_of_norm_le_const (by simp) hbd
      _ = C_ker * ‖a - b‖ ^ (-s) := by simp [Real.volume_real_Ioc]
  set K_dy : ℕ := dyadicN W
  let K_rem_sh : Amb d → Amb d → ℝ := fun a b => stressChi ‖a - b‖ * K_rem a b
  let F_k : ℕ → ℝ → Amb d → Amb d → ℝ := fun k τ a b =>
    (1 - clamp τ) * (χ_B a * χ_B b * shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1)) *
      deformK2 hd hz hUz R s (clamp τ * δ) a b)
  let K_rem_k : ℕ → Amb d → Amb d → ℝ := fun k a b =>
    ∫ τ in Set.Ioc (0 : ℝ) 1, F_k k τ a b
  -- Joint continuity of `F_k` on `ℝ × (Amb d × Amb d)` for each `k < K_dy`
  have hFk_cont : ∀ k ∈ Finset.range K_dy,
      Continuous (fun p : ℝ × (Amb d × Amb d) => F_k k p.1 p.2.1 p.2.2) := fun k _ =>
    deform_Fk_continuous hd hz hUz hR hW_pos hWR hδ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))
  -- Pointwise telescoping identity on `B × B` (`a ≠ b`)
  have htele_pt : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      K_def a b = K_0 a b + (δ * K_1 a b + δ ^ 2 * (K_rem_sh a b + ∑ k ∈ Finset.range K_dy, K_rem_k k a b)) := fun a ha b hb hab => by
    have ha8 : ‖a - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith [hB_dist a ha]
    have hb8 : ‖b - R • z‖ ≤ (Part4aEqualAreaAndDiv.c_ea' d / 8) * R := by linarith [hB_dist b hb]
    have htay := deform_rpow_taylor_pointwise hd hz hUz (s := s) hR hδ ha8 hb8 hab
    have hKrem_eq : K_rem a b = ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) * deformK2 hd hz hUz R s (τ * δ) a b :=
      setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by rw [hclamp_Ioc τ hτ]
    have hab_4W : ‖a - b‖ ≤ 4 * W := by
      have htri : ‖a - b‖ ≤ ‖a - R • z‖ + ‖b - R • z‖ := by
        have := norm_add_le (a - R • z) (R • z - b); rw [norm_sub_rev (R • z)] at this; simpa [sub_add_sub_cancel] using this
      linarith [hB_dist a ha, hB_dist b hb]
    have htele1 : stressChi ‖a - b‖ + ∑ k ∈ Finset.range K_dy, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1)) = 1 := by
      have h1 := shellBump_telescoping ‖a - b‖ K_dy
      have h2 : stressChi (‖a - b‖ / (2 : ℝ) ^ K_dy) = 1 :=
        stressChi_one_of_Icc (by positivity) (by rw [div_le_one (by positivity)]; exact hab_4W.trans (dyadicN_ge hW1))
      linarith
    have hχa : χ_B a = 1 := stressChi_one_of_Icc (by positivity) (by rw [div_le_one (by positivity)]; exact hB_dist a ha)
    have hχb : χ_B b = 1 := stressChi_one_of_Icc (by positivity) (by rw [div_le_one (by positivity)]; exact hB_dist b hb)
    have hk_eq : ∀ k ∈ Finset.range K_dy, K_rem_k k a b = shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1)) * K_rem a b := fun k _ => by
      dsimp only [K_rem_k, K_rem, F_k]
      rw [hχa, hχb, one_mul, one_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by rw [hclamp_Ioc τ hτ]; ring
    have hsum_k : K_rem_sh a b + ∑ k ∈ Finset.range K_dy, K_rem_k k a b = K_rem a b := by
      rw [Finset.sum_congr rfl hk_eq, ← Finset.sum_mul]
      dsimp only [K_rem_sh]
      calc stressChi ‖a - b‖ * K_rem a b + (∑ k ∈ Finset.range K_dy, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) * K_rem a b
          = (stressChi ‖a - b‖ + ∑ k ∈ Finset.range K_dy, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) * K_rem a b := by ring
        _ = K_rem a b := by rw [htele1, one_mul]
    rw [hsum_k, hKrem_eq]
    dsimp only [K_def, K_0, K_1] at htay ⊢
    linarith
  -- Integrability of `K_0`, `K_1`, `K_rem_sh`, and `∑ k, K_rem_k` on `B × B`
  have hK0_int := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hB_meas hB_meas
    (K := K_0) ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
    zero_le_one (fun a b => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])
  have hK1_meas : Measurable (Function.uncurry (fun a b => if a ∈ B ∧ b ∈ B then K_1 a b else 0)) := by
    have hopen : IsOpen (Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R) ×ˢ
        Metric.ball (R • z) ((Part4aEqualAreaAndDiv.c_ea' d / 4) * R)) := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hv_m : Measurable (fun a : Amb d => if a ∈ B then Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a else 0) := by
      have hcd_v := Part4bGeomOps.eaDeformVec_contDiffOn hd hz hUz hR (rankTwoAmb d hd U)
      have hsub_o : B ⊆ Metric.ball (R • z) (Part4aEqualAreaAndDiv.c_ea' d * R) := fun y hy => by
        rw [Metric.mem_ball, dist_eq_norm]; nlinarith [hB_dist y hy, hWR, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
      have hmeas_v : Measurable (Set.indicator B (Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U))) :=
        measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hB_meas hsub_o hcd_v.continuousOn
      have hfeq : (fun a : Amb d => if a ∈ B then Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) a else 0) =
          Set.indicator B (Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U)) := by
        ext a; by_cases ha : a ∈ B <;> simp [ha]
      rw [hfeq]; exact hmeas_v
    have heq : Function.uncurry (fun a b => if a ∈ B ∧ b ∈ B then K_1 a b else 0) =
        fun q : Amb d × Amb d => if q ∈ B ×ˢ B then
          -s * ‖q.1 - q.2‖ ^ (-s - 2) *
            ⟪(if q.1 ∈ B then Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) q.1 else 0) -
              (if q.2 ∈ B then Part4bGeomOps.eaDeformVec d z U R (rankTwoAmb d hd U) q.2 else 0),
              q.1 - q.2⟫_ℝ else 0 := by
      ext ⟨a, b⟩; by_cases h : a ∈ B ∧ b ∈ B
      · simp [h, K_1, deformK1]
      · simp [h]
    rw [heq]
    refine Measurable.ite (hB_meas.prod hB_meas) ?_ measurable_const
    exact (measurable_const.mul ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s - 2))).mul
      (((hv_m.comp measurable_fst).sub (hv_m.comp measurable_snd)).inner (continuous_fst.sub continuous_snd).measurable)
  let K_1_B : Amb d → Amb d → ℝ := fun a b => if a ∈ B ∧ b ∈ B then K_1 a b else 0
  have hK1_int := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hB_meas hB_meas
    (K := K_1_B) (M := C_ker) hK1_meas (by linarith [hC_ker]) (fun a b => by
      dsimp only [K_1_B]; split_ifs with h
      · by_cases hab : a = b
        · subst hab; simp [K_1, deformK1]; positivity
        · exact (hker hz hUz hR hW1 hWR hδ le_rfl (by linarith [hW1])).2.2.1 a b
            (by linarith [hB_dist a h.1]) (by linarith [hB_dist b h.2]) hab |>.2
      · rw [abs_zero]; positivity)
  have hKk_cont_ab : ∀ k ∈ Finset.range K_dy, Continuous (Function.uncurry (K_rem_k k)) := fun k hk => by
    have hc := hFk_cont k hk
    refine continuous_iff_continuousAt.mpr fun q => ?_
    change ContinuousAt (fun p : Amb d × Amb d => ∫ τ in Set.Ioc (0 : ℝ) 1, F_k k τ p.1 p.2) q
    exact continuousAt_setIntegral_Ioc_of_continuousOn (G := fun τ (p : Amb d × Amb d) => F_k k τ p.1 p.2)
      zero_lt_one hc.continuousOn
  have hKsum_int := integrable_cont_prod_sigma (N := N) hB_meas hB_meas
    (K := fun a b => ∑ k ∈ Finset.range K_dy, K_rem_k k a b)
    (continuous_finsetSum _ fun k hk => hKk_cont_ab k hk)
  let K_sh_B : Amb d → Amb d → ℝ := fun a b => if a ∈ B ∧ b ∈ B ∧ a ≠ b then K_rem_sh a b else 0
  have hKsh_meas : Measurable (Function.uncurry K_sh_B) :=
    deform_Ksh_measurable hd hz hUz hR hW_pos hWR hδ hB_meas hB_dist
  have hKsh_int := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hB_meas hB_meas
    (K := K_sh_B) (M := C_ker) hKsh_meas (by linarith [hC_ker]) (fun a b => by
      dsimp only [K_sh_B]; split_ifs with h
      · dsimp only [K_rem_sh]
        rw [abs_mul, abs_of_nonneg (stressChi_nonneg _)]
        calc stressChi ‖a - b‖ * |K_rem a b|
            ≤ 1 * (C_ker * ‖a - b‖ ^ (-s)) :=
              mul_le_mul (stressChi_le_one _) (hKrem_dom a b (by linarith [hB_dist a h.1]) (by linarith [hB_dist b h.2.1]) h.2.2) (abs_nonneg _) zero_le_one
          _ = C_ker * ‖a - b‖ ^ (-s) := one_mul _
      · rw [abs_zero]; positivity)
  -- Split `ptsDoubleOn K_def - localEnergy - δ * ptsDoubleOn K_1` into `δ^2 * (short + ∑ shells)`
  have hsplit : ptsDoubleOn d N N N x x B B K_def - localEnergy d N N x B s -
        δ * ptsDoubleOn d N N N x x B B K_1 =
      δ ^ 2 * (ptsDoubleOn d N N N x x B B K_sh_B +
        ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x B B (K_rem_k k)) := by
    have hK1_eq : ptsDoubleOn d N N N x x B B K_1 = ptsDoubleOn d N N N x x B B K_1_B :=
      ptsDoubleOn_congr (fun y₁ y₂ h1 h2 _ => by
        dsimp only [K_1_B]; simp only [h1, h2, and_self, ite_true]) hd
    have hsum_eq : ptsDoubleOn d N N N x x B B (fun a b => ∑ k ∈ Finset.range K_dy, K_rem_k k a b) =
        ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x B B (K_rem_k k) :=
      ptsDoubleOn_finset_sum_cont hB_meas hB_meas (Finset.range K_dy) K_rem_k fun k hk => hKk_cont_ab k hk
    have hcomb : ptsDoubleOn d N N N x x B B K_def =
        ptsDoubleOn d N N N x x B B (fun a b => K_0 a b + (δ * K_1_B a b +
          δ ^ 2 * (K_sh_B a b + ∑ k ∈ Finset.range K_dy, K_rem_k k a b))) := by
      refine ptsDoubleOn_congr (fun y₁ y₂ h1 h2 hne => ?_) hd
      have hne_R : R • (y₁ : Amb d) ≠ R • (y₂ : Amb d) := fun h => hne (Subtype.ext (smul_right_injective (Amb d) hR.ne' h))
      have ht := htele_pt _ h1 _ h2 hne_R
      dsimp only [K_1_B, K_sh_B]
      split_ifs with ha hb
      · exact ht
      · exact absurd ⟨h1, h2, hne_R⟩ hb
      · exact absurd ⟨h1, h2⟩ ha
      · exact absurd ⟨h1, h2⟩ ha
    have hadd_int : ∀ (F G : Amb d → Amb d → ℝ),
        (∀ a : S d, Integrable (fun b : S d => B.indicator (F (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) →
        (∀ b : S d, Integrable (fun a : S d => B.indicator (fun y => F y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) →
        Integrable (fun p : S d × S d => B.indicator (fun x' => B.indicator (F x') (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
        (∀ a : S d, Integrable (fun b : S d => B.indicator (G (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) →
        (∀ b : S d, Integrable (fun a : S d => B.indicator (fun y => G y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) →
        Integrable (fun p : S d × S d => B.indicator (fun x' => B.indicator (G x') (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
        (∀ a : S d, Integrable (fun b : S d => B.indicator (fun y => F (R • (a : Amb d)) y + G (R • (a : Amb d)) y) (R • (b : Amb d))) (sigma d)) ∧
        (∀ b : S d, Integrable (fun a : S d => B.indicator (fun y => F y (R • (b : Amb d)) + G y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) ∧
        Integrable (fun p : S d × S d => B.indicator (fun x' => B.indicator (fun y' => F x' y' + G x' y') (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
      fun F G hF1 hF2 hF3 hG1 hG2 hG3 => ⟨fun a => ((hF1 a).add (hG1 a)).congr (Eventually.of_forall fun b => by
          dsimp only [Pi.add_apply]; by_cases hb : R • (b : Amb d) ∈ B
          · simp only [Set.indicator_of_mem hb]
          · simp only [Set.indicator_of_notMem hb, add_zero]),
        fun b => ((hF2 b).add (hG2 b)).congr (Eventually.of_forall fun a => by
          dsimp only [Pi.add_apply]; by_cases ha : R • (a : Amb d) ∈ B
          · simp only [Set.indicator_of_mem ha]
          · simp only [Set.indicator_of_notMem ha, add_zero]),
        (hF3.add hG3).congr (Eventually.of_forall fun p => by
          dsimp only [Pi.add_apply]; by_cases h1 : R • (p.1 : Amb d) ∈ B
          · by_cases h2 : R • (p.2 : Amb d) ∈ B
            · simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
            · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
          · simp only [Set.indicator_of_notMem h1, add_zero])⟩
    have hsmul_int : ∀ (F : Amb d → Amb d → ℝ) (c : ℝ),
        (∀ a : S d, Integrable (fun b : S d => B.indicator (F (R • (a : Amb d))) (R • (b : Amb d))) (sigma d)) →
        (∀ b : S d, Integrable (fun a : S d => B.indicator (fun y => F y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) →
        Integrable (fun p : S d × S d => B.indicator (fun x' => B.indicator (F x') (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) →
        (∀ a : S d, Integrable (fun b : S d => B.indicator (fun y => c * F (R • (a : Amb d)) y) (R • (b : Amb d))) (sigma d)) ∧
        (∀ b : S d, Integrable (fun a : S d => B.indicator (fun y => c * F y (R • (b : Amb d))) (R • (a : Amb d))) (sigma d)) ∧
        Integrable (fun p : S d × S d => B.indicator (fun x' => B.indicator (fun y' => c * F x' y') (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) ((sigma d).prod (sigma d)) :=
      fun F c h1 h2 h3 => ⟨fun a => ((h1 a).const_mul c).congr (Eventually.of_forall fun b => by
          dsimp only; by_cases hb : R • (b : Amb d) ∈ B <;> simp only [Set.indicator, hb, ite_true, ite_false, mul_zero]),
        fun b => ((h2 b).const_mul c).congr (Eventually.of_forall fun a => by
          dsimp only; by_cases ha : R • (a : Amb d) ∈ B <;> simp only [Set.indicator, ha, ite_true, ite_false, mul_zero]),
        (h3.const_mul c).congr (Eventually.of_forall fun p => by
          dsimp only; by_cases ha : R • (p.1 : Amb d) ∈ B
          · by_cases hb : R • (p.2 : Amb d) ∈ B <;> simp only [Set.indicator, ha, hb, ite_true, ite_false, mul_zero]
          · simp only [Set.indicator, ha, ite_false, mul_zero])⟩
    let K_sum : Amb d → Amb d → ℝ := fun a b => ∑ k ∈ Finset.range K_dy, K_rem_k k a b
    let K_rem_tot : Amb d → Amb d → ℝ := fun a b => K_sh_B a b + K_sum a b
    let K_dK1 : Amb d → Amb d → ℝ := fun a b => δ * K_1_B a b
    let K_d2rem : Amb d → Amb d → ℝ := fun a b => δ ^ 2 * K_rem_tot a b
    let K_tail : Amb d → Amb d → ℝ := fun a b => K_dK1 a b + K_d2rem a b
    have hrem_int := hadd_int K_sh_B K_sum hKsh_int.1 hKsh_int.2.1 hKsh_int.2.2 hKsum_int.1 hKsum_int.2.1 hKsum_int.2.2
    have hdK1_int := hsmul_int K_1_B δ hK1_int.1 hK1_int.2.1 hK1_int.2.2
    have hd2rem_int := hsmul_int K_rem_tot (δ ^ 2) hrem_int.1 hrem_int.2.1 hrem_int.2.2
    have htail_int := hadd_int K_dK1 K_d2rem hdK1_int.1 hdK1_int.2.1 hdK1_int.2.2 hd2rem_int.1 hd2rem_int.2.1 hd2rem_int.2.2
    have ha1 := ptsDoubleOn_add (K₁ := K_0) (K₂ := K_tail)
      (fun i => hK0_int.1 (x i)) (fun i => htail_int.1 (x i))
      (fun j => hK0_int.2.1 (x j)) (fun j => htail_int.2.1 (x j)) hK0_int.2.2 htail_int.2.2
    have ha2 := ptsDoubleOn_add (K₁ := K_dK1) (K₂ := K_d2rem)
      (fun i => hdK1_int.1 (x i)) (fun i => hd2rem_int.1 (x i))
      (fun j => hdK1_int.2.1 (x j)) (fun j => hd2rem_int.2.1 (x j)) hdK1_int.2.2 hd2rem_int.2.2
    have ha3 := ptsDoubleOn_add (K₁ := K_sh_B) (K₂ := K_sum)
      (fun i => hKsh_int.1 (x i)) (fun i => hKsum_int.1 (x i))
      (fun j => hKsh_int.2.1 (x j)) (fun j => hKsum_int.2.1 (x j)) hKsh_int.2.2 hKsum_int.2.2
    have hs1 : ptsDoubleOn d N N N x x B B K_dK1 = δ * ptsDoubleOn d N N N x x B B K_1_B :=
      ptsDoubleOn_smul δ K_1_B
    have hs2 : ptsDoubleOn d N N N x x B B K_d2rem = δ ^ 2 * ptsDoubleOn d N N N x x B B K_rem_tot :=
      ptsDoubleOn_smul (δ ^ 2) K_rem_tot
    have hcomb' : ptsDoubleOn d N N N x x B B K_def = ptsDoubleOn d N N N x x B B (fun a b => K_0 a b + K_tail a b) := hcomb
    rw [hcomb', ha1, ha2, hs1, hs2, ha3, hsum_eq, ← hK1_eq]
    unfold localEnergy; dsimp only [K_0]; ring
  rw [hsplit, abs_mul, abs_of_nonneg (sq_nonneg δ)]
  -- Bound short-range term
  have hcard_B : ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ B)).card : ℝ) ≤ C_card * W ^ d := by
    let I_f := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ B)
    let A_S : Finset (S d) := I_f.image x
    have hcard_eq : I_f.card = A_S.card := by
      have hinj : Function.Injective x := fun i j hij => by
        by_contra hne; have hsep := sep_rescaled hcfg hne; dsimp only at hsep
        rw [hij, sub_self, norm_zero] at hsep; linarith
      exact (Finset.card_image_of_injective I_f hinj).symm
    rw [hcard_eq]
    have hpk := hbp hz hUz hR hW_pos hW_le_cea (r := r0) hr0_pos (by linarith [hW1, hr0_le1]) A_S
      (fun a ha => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact hB_sub (Finset.mem_filter.mp hi).2)
      (fun a ha b hb hab => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        have hij : i ≠ j := fun h => hab (by rw [h])
        have hsep := sep_rescaled hcfg hij
        exact (by linarith [min_le_left (c_sep / 2) 1] : r0 ≤ c_sep).trans hsep)
    refine hpk.trans_eq ?_; dsimp only [C_card]; rw [div_eq_mul_inv, mul_pow, one_div]; ring
  have hvol_B : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ B} ≤ C_vol * W ^ d := by
    have hsub : {y : S d | R • (y : Amb d) ∈ B} ⊆ {y : S d | R • (y : Amb d) ∈ eaBall d z U R W} :=
      fun y hy => hB_sub hy
    have hm_le : (sigma d).real {y : S d | R • (y : Amb d) ∈ B} ≤
        (sigma d).real {y : S d | R • (y : Amb d) ∈ eaBall d z U R W} :=
      measureReal_mono hsub (measure_ne_top (sigma d) _)
    have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by
      nlinarith only [hWR, hc'_le_cea, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
    calc (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ B}
        ≤ (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ eaBall d z U R W} :=
          mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg N)
      _ = C_vol * W ^ d := by
          dsimp only [C_vol, vol1]
          exact eaBall_N_sigma_real hd hcfg.hN hz hUz hW_pos.le hW_lt_cea
  have hsep_B : ∀ i j : Fin N, i ≠ j → R • (x i : Amb d) ∈ B → R • (x j : Amb d) ∈ B →
      c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖ := fun i j hij _ _ => sep_rescaled hcfg hij
  have hshort_val : |ptsDoubleOn d N N N x x B B K_sh_B| ≤ C_short_tot * W ^ d := by
    have hdom : ∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ B → R • (y₂ : Amb d) ∈ B → y₁ ≠ y₂ →
        |K_sh_B (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤ C_ker * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d)) := fun y₁ y₂ h1 h2 hne => by
      have hne_R : R • (y₁ : Amb d) ≠ R • (y₂ : Amb d) := fun h => hne (Subtype.ext (smul_right_injective (Amb d) hR.ne' h))
      dsimp only [K_sh_B, K_rem_sh, shortRieszK]
      split_ifs with hcond
      swap; · exact absurd ⟨h1, h2, hne_R⟩ hcond
      rw [abs_mul, abs_of_nonneg (stressChi_nonneg _)]
      have hd1 := hKrem_dom _ _ (by linarith [hB_dist _ h1]) (by linarith [hB_dist _ h2]) hne_R
      calc stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ * |K_rem (R • (y₁ : Amb d)) (R • (y₂ : Amb d))|
          ≤ stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ * (C_ker * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s)) :=
            mul_le_mul_of_nonneg_left hd1 (stressChi_nonneg _)
        _ = C_ker * (stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s)) := by ring
    have hs := hshort_bd hcfg.hN hB_meas hB_meas (M₁ := C_card * W ^ d) (M₂ := C_card * W ^ d) (V₁ := C_vol * W ^ d)
      (by positivity) (by positivity) (by have := sphereArea_pos d; positivity) (by linarith [hC_ker]) (K_sh := K_sh_B)
      hdom hsep_B hsep_B (fun i j hij => hsep_B i j (fun h => hij (by rw [h]))) hcard_B hcard_B hvol_B
    refine hs.trans_eq ?_; dsimp only [C_short_tot]; ring
  -- Bound each dyadic shell `k < K_dy` by pulling `∫ τ in Ioc 0 1` outside `ptsDoubleOn`
  have hshell_k : ∀ k ∈ Finset.range K_dy,
      |ptsDoubleOn d N N N x x B B (K_rem_k k)| ≤
        (C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) := fun k hk => by
    set rk : ℝ := (2 : ℝ) ^ (k + 1)
    have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
    have hrk_pos : 0 < rk := by positivity
    have hrk_le_32W : rk ≤ 32 * W := by
      have h1 : k + 1 ≤ K_dy := Finset.mem_range.mp hk
      have h2 := dyadicN_le hW1
      have h3 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K_dy := pow_le_pow_right₀ (by norm_num) h1
      dsimp only [rk]; linarith only [h2, h3]
    have h8rk : 8 * rk ≤ 3 * R := by
      have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
      nlinarith only [hrk_le_32W, hWR, hc'_le8, Part4aEqualAreaAndDiv.c_ea'_pos d hd, hR]
    rw [ptsDoubleOn_integral_Ioc hB_meas hB_meas (hFk_cont k hk)]
    -- For each `τ ∈ Ioc 0 1`, apply `ptsDoubleOn_biv_shell_bound` to `F_k k τ`
    have hnet : ∀ A : Finset (S d),
        (∀ a ∈ A, a ∈ {y : S d | R • (y : Amb d) ∈ B ∧ ∃ y₂ : S d, R • (y₂ : Amb d) ∈ B ∧
          ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * rk}) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → rk / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
        (A.card : ℝ) ≤ (C_bp * (32 : ℝ) ^ d) * (W / rk) ^ d := fun A hA hsepA => by
      have hsepR : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → rk ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a ha b hb hab => by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        have := (div_le_iff₀ hR).mp (hsepA a ha b hb hab)
        linarith only [this]
      by_cases hrkW : rk ≤ 4 * W
      · have h1 := hbp hz hUz hR hW_pos hW_le_cea hrk_pos hrkW A (fun a ha => hB_sub (hA a ha).1) hsepR
        have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        calc (A.card : ℝ) ≤ C_bp * (W / rk) ^ d := h1
          _ ≤ (C_bp * (32 : ℝ) ^ d) * (W / rk) ^ d :=
              mul_le_mul_of_nonneg_right (by nlinarith only [hC_bp, h32]) (by positivity)
      · push Not at hrkW
        have hsepW : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → W ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖ := fun a ha b hb hab =>
          (by linarith only [hrkW, hW_pos] : W ≤ rk).trans (hsepR a ha b hb hab)
        have h1 := hbp hz hUz hR hW_pos hW_le_cea hW_pos (by linarith only [hW_pos]) A (fun a ha => hB_sub (hA a ha).1) hsepW
        rw [div_self hW_pos.ne', one_pow, mul_one] at h1
        have h32W : (1 : ℝ) ≤ (32 * (W / rk)) ^ d := one_le_pow₀ (by rw [← mul_div_assoc, one_le_div hrk_pos]; linarith only [hrk_le_32W])
        rw [mul_pow] at h32W
        calc (A.card : ℝ) ≤ C_bp := h1
          _ = C_bp * 1 := (mul_one _).symm
          _ ≤ C_bp * ((32 : ℝ) ^ d * (W / rk) ^ d) := mul_le_mul_of_nonneg_left h32W hC_bp.le
          _ = (C_bp * (32 : ℝ) ^ d) * (W / rk) ^ d := by ring
    have hpt_bd : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
        ‖ptsDoubleOn d N N N x x B B (F_k k τ)‖ ≤
          (C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) := fun τ hτ => by
      rw [Real.norm_eq_abs]
      have hker_τ := hker hz hUz hR hW1 hWR (hclamp_bd τ) hrk1 hrk_le_32W
      have h1τ : 0 ≤ 1 - clamp τ ∧ 1 - clamp τ ≤ 1 := by
        rw [hclamp_Ioc τ hτ]; exact ⟨by linarith only [hτ.2], by linarith only [hτ.1]⟩
      have hFk_cd : ContDiff ℝ ((2 * m_ord : ℕ)) (Function.uncurry (F_k k τ)) :=
        contDiff_const.mul hker_τ.1
      have hFk_diag : ∀ a : Amb d, F_k k τ a a = 0 := fun a => by
        dsimp only [F_k]; rw [sub_self, norm_zero, zero_div, shellBump_zero_of_abs_le_half (by norm_num), mul_zero, zero_mul, mul_zero]
      have hFk_supp : ∀ a b : Amb d, 2 * rk < ‖a - b‖ → F_k k τ a b = 0 := fun a b hab => by
        dsimp only [F_k]
        rw [shellBump_zero_of_two_le_abs (by rw [abs_of_nonneg (by positivity), le_div_iff₀ hrk_pos]; linarith only [hab]), mul_zero, zero_mul, mul_zero]
      have hFk_d : ∀ l ≤ 2 * m_ord, ∀ q : Amb d × Amb d,
          ‖iteratedFDeriv ℝ l (Function.uncurry (F_k k τ)) q‖ ≤ (C_ker * rk ^ (-s)) * rk ^ (-(l : ℝ)) := fun l hl q => by
        have hsc := iteratedFDeriv_const_smul_apply' (i := l) (a := 1 - clamp τ) (x := q)
          (hker_τ.1.contDiffAt.of_le (by exact_mod_cast hl))
        change ‖iteratedFDeriv ℝ l (fun p => (1 - clamp τ) • (Function.uncurry (fun a b =>
          χ_B a * χ_B b * shellBump (‖a - b‖ / rk) * deformK2 hd hz hUz R s (clamp τ * δ) a b)) p) q‖ ≤ _
        rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1τ.1]
        have hk2_d := (hker_τ.2.2.2 l hl q).1
        have hpow : rk ^ (-s - (l : ℝ)) = rk ^ (-s) * rk ^ (-(l : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add hrk_pos]
        rw [hpow] at hk2_d
        calc (1 - clamp τ) * ‖_‖ ≤ 1 * (C_ker * (rk ^ (-s) * rk ^ (-(l : ℝ)))) :=
              mul_le_mul h1τ.2 hk2_d (norm_nonneg _) zero_le_one
          _ = (C_ker * rk ^ (-s)) * rk ^ (-(l : ℝ)) := by ring
      have hb := hsh_bd hcfg.hN hp_pos.le hB_cc hB_cc hrk1 h8rk (by positivity) (by positivity)
        hFk_cd hFk_diag hFk_supp hFk_d hnet
      have hrk_a : rk ^ (-a_exp) ≤ ((2 : ℝ) ^ k) ^ (-a_exp) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by linarith only [ha_pos])
      have hexp : rk ^ (-s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p)) = W ^ d * rk ^ (-a_exp) := by
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast rk d, ← Real.rpow_neg hrk_pos.le]
        calc rk ^ (-s) * (W ^ d * rk ^ (-(d : ℝ))) * rk ^ (2 * ((d : ℝ) - p))
            = W ^ d * (rk ^ (-s) * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p))) := by ring
          _ = W ^ d * rk ^ (-s + -(d : ℝ) + 2 * ((d : ℝ) - p)) := by
              rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
          _ = W ^ d * rk ^ (-a_exp) := by congr 2; dsimp only [a_exp]; ring
      calc |ptsDoubleOn d N N N x x B B (F_k k τ)|
          ≤ C_sh * C_cut * C_cut * (C_ker * rk ^ (-s)) * ((C_bp * (32 : ℝ) ^ d) * (W / rk) ^ d) *
              rk ^ (2 * ((d : ℝ) - p)) := hb
        _ = C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) *
              (rk ^ (-s) * (W / rk) ^ d * rk ^ (2 * ((d : ℝ) - p))) := by ring
        _ = (C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * rk ^ (-a_exp) := by rw [hexp]; ring
        _ ≤ (C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) :=
            mul_le_mul_of_nonneg_left hrk_a (by positivity)
    calc |∫ τ in Set.Ioc (0 : ℝ) 1, ptsDoubleOn d N N N x x B B (F_k k τ)|
        ≤ ((C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp)) *
            volume.real (Set.Ioc (0 : ℝ) 1) := norm_setIntegral_le_of_norm_le_const (by simp) hpt_bd
      _ = (C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) := by
            simp [Real.volume_real_Ioc]
  -- Sum geometric series and combine with short-range bound
  have hshells_tot : |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x B B (K_rem_k k)| ≤ C_shell_tot * W ^ d := by
    calc |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x B B (K_rem_k k)|
        ≤ ∑ k ∈ Finset.range K_dy, |ptsDoubleOn d N N N x x B B (K_rem_k k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K_dy,
            (C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * ((2 : ℝ) ^ k) ^ (-a_exp) :=
          Finset.sum_le_sum hshell_k
      _ = (C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) *
            ∑ k ∈ Finset.range K_dy, ((2 : ℝ) ^ k) ^ (-a_exp) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_sh * C_cut * C_cut * C_ker * (C_bp * (32 : ℝ) ^ d) * W ^ d) * C_dy :=
          mul_le_mul_of_nonneg_left (hdy K_dy) (by positivity)
      _ = C_shell_tot * W ^ d := by dsimp only [C_shell_tot]; ring
  calc δ ^ 2 * |ptsDoubleOn d N N N x x B B K_sh_B +
          ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x B B (K_rem_k k)|
      ≤ δ ^ 2 * (|ptsDoubleOn d N N N x x B B K_sh_B| +
          |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x B B (K_rem_k k)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg δ)
    _ ≤ δ ^ 2 * (C_short_tot * W ^ d + C_shell_tot * W ^ d) :=
        mul_le_mul_of_nonneg_left (add_le_add hshort_val hshells_tot) (sq_nonneg δ)
    _ = C_tay * δ ^ 2 * W ^ d := by dsimp only [C_tay]; ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless
