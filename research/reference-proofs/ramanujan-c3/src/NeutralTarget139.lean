import CompactTarget139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2

def NeutralTarget (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ K : Set B.G, IsCompact K ∧ ∀ S : Subgroup B.G, IsCompact (S : Set B.G) →
    ∃ g : B.G, g.val ∈ B.J ∧ ∀ b ∈ S, g*b*g⁻¹ ∈ K

theorem neutral_of_common (B : DualFrame W (Fin m → ℂ)) (h : CommonTarget B.G) : NeutralTarget B := by
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let t : Set.range B.proj → B.G := fun d => d.property.choose
  have ht (d : Set.range B.proj) : B.proj (t d) = d.val := d.property.choose_spec
  obtain ⟨K,hk,h⟩ := h
  let f := fun d (x : B.G) => (t d)⁻¹*x*t d
  refine ⟨⋃ d, f d '' K,isCompact_iUnion (fun d => hk.image ?_),?_⟩
  · exact (continuous_const.mul continuous_id).mul continuous_const
  intro S hs
  obtain ⟨g,hg⟩ := h S hs
  let d : Set.range B.proj := ⟨B.proj g,g,rfl⟩
  refine ⟨(t d)⁻¹*g,?_,fun b hb => Set.mem_iUnion.mpr ⟨d,_,hg b hb,?_⟩⟩
  · rw [← B.kernel,map_mul,map_inv,ht]
    exact inv_mul_cancel _
  unfold f
  group

theorem target_bound (B : DualFrame W (Fin m → ℂ)) (h : NeutralTarget B) (D : WeilFrame W) :
    UniformBound D B := by
  obtain ⟨K,hk,h⟩ := h
  have hc : Continuous (fun g : B.G => ‖(GLop m g.val).val‖) :=
    (Units.continuous_val.comp ((embedding m).continuous.comp continuous_subtype_val)).norm
  obtain ⟨R,hR⟩ := hk.bddAbove_image hc.continuousOn
  refine ⟨R,fun Q φ he hb => ?_⟩
  obtain ⟨g,hg,hu⟩ := h _ (compact_joint φ he hb)
  refine ⟨g,hg,fun w => ?_,fun s hs => ?_⟩
  · have e : φ (w,1) ∈ jointGroup φ := subset_closure ⟨(w,1),rfl⟩
    exact hR ⟨_,hu _ e,rfl⟩
  have e : φ (1,s) ∈ jointGroup φ := subset_closure ⟨(1,⟨s,hs⟩),rfl⟩
  exact hR ⟨_,hu _ e,rfl⟩

#print axioms neutral_of_common
#print axioms target_bound
