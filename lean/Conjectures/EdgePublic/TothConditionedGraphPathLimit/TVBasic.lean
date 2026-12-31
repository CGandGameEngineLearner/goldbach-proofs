import Mathlib

noncomputable section
open MeasureTheory
namespace GPathSigned

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]

private lemma one_set (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : Z → ℝ} (hμ : Integrable g μ) (hν : Integrable g ν)
    (hg : ∀ z, |g z| ≤ 1) {s : Set Z} (hle : μ.restrict s ≤ ν.restrict s) :
    |(∫ z in s, g z ∂μ) - (∫ z in s, g z ∂ν)| ≤ ν.real s - μ.real s := by
  have hi := (integrable_const (μ := ν.restrict s) (1:ℝ))
  have hj := (integrable_const (μ := μ.restrict s) (1:ℝ))
  have hadd := integral_mono_measure hle
    (Filter.Eventually.of_forall fun z => show 0 ≤ (1:ℝ) + g z from
      neg_le_iff_add_nonneg'.mp (abs_le.mp (hg z)).1) (hi.add hν.integrableOn)
  have hsub := integral_mono_measure hle
    (Filter.Eventually.of_forall fun z => show 0 ≤ (1:ℝ) - g z from
      sub_nonneg.mpr (abs_le.mp (hg z)).2) (hi.sub hν.integrableOn)
  rw [integral_add hj hμ.integrableOn,integral_add hi hν.integrableOn] at hadd
  rw [integral_sub hj hμ.integrableOn,integral_sub hi hν.integrableOn] at hsub
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hadd hsub
  rw [abs_sub_le_iff]
  exact ⟨by linarith only [hadd],by linarith only [hsub]⟩

lemma signed_tv (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : Z → ℝ} (hm : Measurable g) (hg : ∀ z, |g z| ≤ 1)
    {δ : ℝ} (htv : ∀ s : Set Z, MeasurableSet s → |μ.real s - ν.real s| ≤ δ) :
    |(∫ z, g z ∂μ) - (∫ z, g z ∂ν)| ≤ 2*δ := by
  have hi (γ : Measure Z) [IsFiniteMeasure γ] : Integrable g γ :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by simpa using hg z)
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
  have h1 := (one_set μ ν (hi _) (hi _) hg hs.le_on).trans
    (abs_sub_le_iff.mp (htv s hs.measurableSet)).2
  have h2 := (one_set ν μ (hi _) (hi _) hg hs.ge_on_compl).trans
    (abs_sub_le_iff.mp (htv sᶜ hs.measurableSet.compl)).1
  rw [← integral_add_compl hs.measurableSet (hi μ),
    ← integral_add_compl hs.measurableSet (hi ν),add_sub_add_comm,two_mul]
  rw [abs_sub_comm] at h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end GPathSigned
end
