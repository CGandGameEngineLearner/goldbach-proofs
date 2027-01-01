import Mathlib
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace V1Assembly.TraceRoute

variable {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N]

theorem haarScale (ν : Measure N) [IsHaarMeasure ν] (a : N ≃ₜ* N) :
    ∃ d : ℝ, 0 < d ∧ Measure.map a ν = ENNReal.ofReal d • ν := by
  refine ⟨(haarScalarFactor (ν.map a) ν : ℝ),
    haarScalarFactor_pos_of_isHaarMeasure _ _, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact isMulLeftInvariant_eq_smul (ν.map a) ν

omit [IsTopologicalGroup N] [SecondCountableTopology N] in
theorem haarFinitePositive (ν : Measure N) [IsHaarMeasure ν] :
    ∃ A : Set N, MeasurableSet A ∧ 0 < ν A ∧ ν A < ∞ := by
  obtain ⟨A,ha,ho,hf⟩ := ν.exists_isOpen_measure_lt_top 1
  exact ⟨A,ho.measurableSet,ho.measure_pos ν ⟨1,ha⟩,hf⟩

#print axioms haarScale
#print axioms haarFinitePositive
end V1Assembly.TraceRoute
