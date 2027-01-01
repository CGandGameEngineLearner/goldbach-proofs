import Mathlib
open MeasureTheory
namespace V1Assembly
theorem periodIntegrable {G D U : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace D] [MeasurableSingletonClass D] [MeasurableSpace U]
    [TopologicalSpace U] [OpensMeasurableSpace U] [CompactSpace U]
    (μ : Measure U) [IsFiniteMeasure μ] (L : Subgroup G) (op : IsOpen (L : Set G))
    (u : U → G) (cu : Continuous u) (δ : D → G) (F : G → ℂ)
    (fix : ∀ a, ∀ k ∈ L, F (a*k) = F a)
    (hs : ∀ a : G, Summable (fun i => F (δ i * a))) (g : G) :
    Integrable (fun p : D × U => F (δ p.1 * (u p.2 * g))) (Measure.count.prod μ) := by
  classical
  let f := fun t : U => fun i : D => F (δ i * (u t * g))
  have lc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have ho := op.preimage (show Continuous (fun s => (u t * g)⁻¹ * (u s * g)) by fun_prop)
    filter_upwards [ho.mem_nhds (show t ∈ _ from by
      change (u t * g)⁻¹ * (u t * g) ∈ L
      simp)] with s hk
    funext i
    simpa [f,mul_assoc] using fix (δ i * (u t * g)) ((u t*g)⁻¹ * (u s*g)) hk
  let S := lc.range_finite.toFinset
  let part := fun w : D → ℂ => {p : D × U | f p.2 = w}.indicator (fun p => w p.1)
  have hi (w : D → ℂ) (hw : w ∈ S) : Integrable (part w) (Measure.count.prod μ) := by
    obtain ⟨t,rfl⟩ := lc.range_finite.mem_toFinset.mp hw
    have h : Integrable (f t) Measure.count := integrable_count_iff.mpr (hs (u t*g)).norm
    exact (h.comp_fst μ).indicator (measurable_snd (lc.isOpen_fiber _).measurableSet)
  have eq : (fun p : D × U => F (δ p.1 * (u p.2 * g))) = fun p => ∑ w ∈ S, part w p := by
    funext p
    rw [Finset.sum_eq_single_of_mem (f p.2) (lc.range_finite.mem_toFinset.mpr ⟨p.2,rfl⟩)]
    · simp [part,Set.indicator,f]
    intro w _ hn
    exact Set.indicator_of_notMem (show f p.2 ≠ w from Ne.symm hn) _
  rw [eq]
  exact integrable_finsetSum S hi
#print axioms periodIntegrable
end V1Assembly
