import Mathlib
open MeasureTheory
namespace V1Assembly.TraceRoute
theorem tagFiber {D U : Type} [Countable D] [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace U] (μ : Measure U) [SigmaFinite μ] (S : Set D) (x : S) :
    let j : S × U → D × U := Prod.map Subtype.val id
    MeasurePreserving j (Measure.count.prod μ) ((Measure.count.prod μ).restrict {p | p.1 ∈ S}) ∧
    ∃ l : D × U → S × U, Measurable l ∧ ∀ t, l (j t) = t := by
  classical
  intro j
  constructor
  · refine ⟨measurable_subtype_coe.prodMap measurable_id,?_⟩
    have h : Measure.map (Subtype.val : S → D) Measure.count = Measure.count.restrict S := by
      apply Measure.ext_of_singleton
      intro d
      rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),
        Measure.restrict_apply (measurableSet_singleton _)]
      by_cases hd : d ∈ S
      · have eq : (Subtype.val : S → D) ⁻¹' {d} = {⟨d,hd⟩} := by
          ext a; simp [Subtype.ext_iff]
        rw [eq,Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hd)]
        simp
      · have eq : (Subtype.val : S → D) ⁻¹' {d} = ∅ := by
          ext a
          simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.notMem_empty,iff_false]
          exact fun e => hd (e ▸ a.property)
        rw [eq,(Set.disjoint_singleton_left.mpr hd).inter_eq]
        simp
    unfold j
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,h,Measure.map_id,
      Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext p
    simp
  let f : D → S := fun d => if h : d ∈ S then ⟨d,h⟩ else x
  refine ⟨Prod.map f id,(measurable_of_countable f).prodMap measurable_id,?_⟩
  rintro ⟨d,t⟩
  simp [j,f]
#print axioms tagFiber
end V1Assembly.TraceRoute
