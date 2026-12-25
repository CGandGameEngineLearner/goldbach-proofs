import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

open Filter MeasureTheory Topology

theorem Conjectures.Bsd.LowerLsWeakLimitPortmanteau :
    (Conjectures.Bsd.LowerSeedBridgeV1.Models.LsWeakLimitPortmanteau) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ _ μ _ f
    exact tendsto_const_nhds
  · intro X _ _ μs μ _ _ _
    simp only [probReal_univ]
    exact tendsto_const_nhds
  · intro X _ _ _ μs μ _ _ h C hC
    -- The given test functions characterize the weak topology on probability measures.
    let p : ℕ → ProbabilityMeasure X := fun n => ⟨μs n, inferInstance⟩
    let q : ProbabilityMeasure X := ⟨μ, inferInstance⟩
    have hp : Tendsto p atTop (𝓝 q) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h
    have hlim : limsup (fun n => μs n C) atTop ≤ μ C :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hp hC
    -- The common bound one permits passage from extended to real masses.
    change limsup (fun n => (μs n C).toReal) atTop ≤ (μ C).toReal
    rw [ENNReal.limsup_toReal_eq (f := atTop) (u := fun n => μs n C) ENNReal.one_ne_top
      (Eventually.of_forall fun _ => prob_le_one)]
    exact ENNReal.toReal_mono (measure_ne_top μ C) hlim
