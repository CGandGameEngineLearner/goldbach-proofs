import OpBound139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2

open PureComparison
variable (φ : W × SL →* B.G) {Q : LocalWD D B}

def jointRep : W × compactSL →* B.G :=
  φ.comp ((MonoidHom.id W).prodMap compactSL.subtype)

theorem joint_bound (he : Completes Q φ) (hb : BoundedWeil (B := B) φ) :
    ∃ R : ℝ, ∀ i, ‖(GLop m (jointRep φ i).val).val‖ ≤ R := by
  let S := boundedFns (W × compactSL)
  have h₁ : controlled S (fun i => wdValue φ (i.1,1)) := by
    intro v l
    obtain ⟨c,hc⟩ := hb v l
    exact ⟨c,fun i => hc i.1⟩
  have h₂ := controlled_sl S he (fun i => i.2.val)
    (fun a => ⟨1,fun i => su_bound i.2 a.1 a.2⟩)
  obtain ⟨c,hc⟩ := op_bound _ (controlled_mul S h₁ h₂)
  refine ⟨c,fun i => ?_⟩
  have e := hc i
  rw [← map_mul] at e
  simpa only [Prod.mk_mul_mk,mul_one,one_mul] using! e

def jointGroup : Subgroup B.G := (jointRep φ).range.topologicalClosure

theorem compact_joint (he : Completes Q φ) (hb : BoundedWeil (B := B) φ) :
    IsCompact (jointGroup φ : Set B.G) := by
  obtain ⟨c,hc⟩ := joint_bound φ he hb
  have h := compact_cut B c
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨i,rfl⟩
  refine ⟨hc i,?_⟩
  change ‖((GLop m (jointRep φ i).val)⁻¹).val‖ ≤ _
  rw [← map_inv,← Subgroup.coe_inv,← map_inv]
  exact hc i⁻¹

#print axioms compact_joint
