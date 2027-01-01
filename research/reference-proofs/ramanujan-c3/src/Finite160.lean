import Projections160
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

theorem finite_probes (r : ℕ) (W : Type) [Fintype W] :
    ∃ t : Finset (Dual ℂ (SpaceVec r)), ∀ v : W → SpaceVec r, (∀ i, ‖v i‖ = 1) →
      ∃ f ∈ t, ∀ i, 1 < ‖f (v i)‖ := by
  let S := Set.univ.pi (fun _ : W => Metric.sphere (0 : SpaceVec r) 1)
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  let U := fun f : Dual ℂ (SpaceVec r) => {v : W → SpaceVec r | ∀ i, 1 < ‖f (v i)‖}
  have ho (f) : IsOpen (U f) := by
    simp only [U,ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((f.continuous_of_finiteDimensional.comp (continuous_apply i)).norm)
  have hu : S ⊆ ⋃ f, U f := by
    intro v hv
    apply mem_iUnion.mpr
    apply amplify
    intro i
    have h : ‖v i‖ = 1 := by simpa [Metric.mem_sphere] using hv i (mem_univ i)
    exact norm_ne_zero_iff.mp (by rw [h];exact one_ne_zero)
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U ho hu
  refine ⟨t,fun v hv => ?_⟩
  have h : v ∈ S := fun i _ => by simpa [Metric.mem_sphere] using hv i
  obtain ⟨f,hf,he⟩ := mem_iUnion₂.mp (ht h)
  exact ⟨f,hf,he⟩

#print axioms finite_probes
