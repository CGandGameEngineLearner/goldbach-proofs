import CompactBall137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2

theorem group_closed (B : DualFrame W (Fin m → ℂ)) : IsClosed (B.G : Set (End ℂ (Fin m → ℂ))ˣ) := by
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let t : Set.range B.proj → B.G := fun d => d.property.choose
  have ht (d : Set.range B.proj) : B.proj (t d) = d.val := d.property.choose_spec
  have e : (B.G : Set (End ℂ (Fin m → ℂ))ˣ) =
      ⋃ d : Set.range B.proj, (fun u : (End ℂ (Fin m → ℂ))ˣ => u * (t d).val⁻¹) ⁻¹' (B.J : Set (End ℂ (Fin m → ℂ))ˣ) := by
    ext u
    rw [Set.mem_iUnion]
    constructor
    · intro hu
      let x : B.G := ⟨u,hu⟩
      let d : Set.range B.proj := ⟨B.proj x,x,rfl⟩
      refine ⟨d,?_⟩
      change (x * (t d)⁻¹).val ∈ B.J
      rw [← B.kernel,map_mul,map_inv,ht]
      exact mul_inv_cancel _
    rintro ⟨d,hd⟩
    have h : u * (t d).val⁻¹ ∈ B.G := B.sub hd
    simpa using B.G.mul_mem h (t d).property
  rw [e]
  exact isClosed_iUnion_of_finite fun d => (closed_neutral analytic_coeff B).preimage
    (continuous_id.mul continuous_const)

theorem compact_cut (B : DualFrame W (Fin m → ℂ)) (R : ℝ) :
    IsCompact {u : B.G | u.val ∈ ball m R} :=
  (group_closed B).isClosedEmbedding_subtypeVal.isCompact_preimage (compact_ball m R)

#print axioms compact_cut
