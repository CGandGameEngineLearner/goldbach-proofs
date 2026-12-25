import Conjectures.Cuts.Refute79862646144ed6bb44188e94.DyadicLaw

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal NNReal
open scoped ENNReal NNReal Topology

namespace Peres

section Modification
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- Transfer the finite-dimensional laws by a measurable path map. -/
private theorem path_law (hX : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, Continuous (X · ω)) :
    ∃ Q : Measure (ContinuousMap NNReal ℝ), IsProbabilityMeasure Q ∧
      IsBrownianReal (fun t (x : ContinuousMap NNReal ℝ) ↦ x t) Q := by
  let f : Ω → ContinuousMap NNReal ℝ := fun ω ↦ ⟨fun t ↦ X t ω, hc ω⟩
  have mf : Measurable f := ContinuousMap.measurable_iff_eval.mpr hm
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  refine ⟨P.map f, inferInstance,
    ⟨⟨fun I ↦ ?_⟩, ae_of_all _ fun x ↦ x.continuous⟩⟩
  have mI : Measurable (fun x : ContinuousMap NNReal ℝ ↦ I.restrict (fun t ↦ x t)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i : NNReal)
  refine ⟨mI.aemeasurable, ?_⟩
  rw [Measure.map_map mI mf]
  exact (hX.hasLaw I).map_eq

end Modification

/-- A probability law of real Brownian motion on continuous nonnegative-time paths.
This provides the existential witness needed to negate a universal assertion over such laws. -/
theorem exists_brownianLaw :
    ∃ P : MeasureTheory.Measure (ContinuousMap NNReal ℝ), MeasureTheory.IsProbabilityMeasure P ∧
      ProbabilityTheory.IsBrownianReal (fun t (x : ContinuousMap NNReal ℝ) => x t) P := by
  let P : Measure (ℝ≥0 → ℝ) :=
    projectiveLimit projectiveFamily isProjectiveMeasureFamily_projectiveFamily
  let X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t x ↦ x t
  have hX : IsPreBrownianReal X P := by
    refine ⟨fun I ↦ ⟨(I.measurable_restrict (X := fun _ ↦ ℝ)).aemeasurable, ?_⟩⟩
    exact isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Y,hm,hmX,hc⟩ := Dyadic.modification hX (fun t => measurable_pi_apply t)
  exact path_law (hX.congr hmX) hm hc

end Peres
