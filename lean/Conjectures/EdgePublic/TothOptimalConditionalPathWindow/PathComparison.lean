import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.PathCylinderAlgebra
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ForbiddenLower

namespace TothOCW

open MeasureTheory
open scoped Classical

noncomputable section

private lemma mass_partition {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {C : Set α} (hC : MeasurableSet C) :
    (μ C).toReal + (μ Cᶜ).toReal = (μ Set.univ).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_add_measure_compl hC]

/-- A one-sided loss estimate on cylinders and a bound on the total mass
give both absolute and conditional comparison on the full path space. -/
theorem path_comparison {d : ℕ} (M H : Measure (PathSpace d))
    [IsFiniteMeasure M] [IsFiniteMeasure H] {G err U V : ℝ}
    (hm : 0 < (M Set.univ).toReal) (hg : 0 < G) (he : 0 ≤ err)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hG : (H Set.univ).toReal = G)
    (hup : (M Set.univ).toReal ≤ G + U * G * err)
    (hlow : ∀ C : Set (PathSpace d), IsFinCyl C →
      (H C).toReal ≤ (M C).toReal + V * G * err) :
    ∀ B : Set (PathSpace d), MeasurableSet B →
      |(M B).toReal - (H B).toReal| ≤ (2 * (U + V)) * G * err ∧
      |(M B).toReal / (M Set.univ).toReal - (H B).toReal / G| ≤ (2 * (U + V)) * err := by
  have hu' := mul_nonneg (mul_nonneg hu hg.le) he
  have hv' := mul_nonneg (mul_nonneg hv hg.le) he
  have htv : ∀ C : Set (PathSpace d), MeasurableSet C →
      |(M C).toReal - (H C).toReal| ≤ ((U + V) * err) * G := by
    apply tv_bound_of_finCyl
    intro C hC
    have hmc := isFinCyl_measurable hC
    have hp := mass_partition M hmc
    have hq := (mass_partition H hmc).trans hG
    have h₁ := hlow C hC
    have h₂ := hlow Cᶜ (isFinCyl_compl hC)
    rw [abs_le]
    constructor <;> linarith
  intro B hB
  have hB' := htv B hB
  have hU := htv Set.univ MeasurableSet.univ
  rw [hG] at hU
  have hle := ENNReal.toReal_mono (measure_ne_top M Set.univ)
    (measure_mono (Set.subset_univ B) : M B ≤ M Set.univ)
  exact ⟨by linarith, by
    rw [mul_assoc]
    exact dist_le_two_mul_of_tv hm hg ENNReal.toReal_nonneg hle hB' hU⟩

lemma forbidden_event_witness {d : ℕ} (M H : Set (PathSpace d) → ℝ) (G c : ℝ)
    (hM : M (forbiddenEvent d) = 0) (hH : c ≤ H (forbiddenEvent d) / G) :
    ∃ B : Set (PathSpace d), MeasurableSet B ∧ c ≤ |M B / M Set.univ - H B / G| := by
  refine ⟨forbiddenEvent d, measurableSet_forbiddenEvent d, ?_⟩
  rw [hM, zero_div, zero_sub, abs_neg]
  exact hH.trans (le_abs_self _)

end
end TothOCW
