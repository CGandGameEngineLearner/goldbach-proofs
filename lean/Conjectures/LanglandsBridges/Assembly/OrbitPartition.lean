import Mathlib
open MeasureTheory
namespace V1Assembly.TraceRoute

theorem orbitPartition {D U : Type} [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace U] (μ : Measure U) [SigmaFinite μ] (S : Set D) (I : Type) [Countable I]
    (A : I → Set D) (part : ∀ d, d ∈ S ↔ ∃ i, d ∈ A i)
    (dis : ∀ i j d, d ∈ A i → d ∈ A j → i = j) :
    (Measure.count.prod μ).restrict {p : D × U | p.1 ∈ S} =
      Measure.sum (fun i => (Measure.count.prod μ).restrict {p : D × U | p.1 ∈ A i}) := by
  let B := fun i => {p : D × U | p.1 ∈ A i}
  have he : {p : D × U | p.1 ∈ S} = ⋃ i, B i := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, B, part]
  rw [he]
  refine Measure.restrict_iUnion (s := B) ?_ ?_
  · intro i j hij
    exact Set.disjoint_left.mpr (fun p hi hj => hij (dis i j p.1 hi hj))
  · intro i
    exact measurable_fst ((Set.to_countable (A i)).measurableSet)

#print axioms orbitPartition
end V1Assembly.TraceRoute
