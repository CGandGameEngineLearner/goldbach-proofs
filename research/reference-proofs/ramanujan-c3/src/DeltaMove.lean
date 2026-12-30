import MoveWindow
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem delta_move (Γ Ξ : Subgroup A) (K : BundleLevel A) (t g : A) :
    deltaCell Γ Ξ (moveLevel K t).group 1 (g*t⁻¹) = deltaCell Γ Ξ K.group t g := by
  have h : cell Γ Ξ (moveLevel K t).group 1 (g*t⁻¹) ↔ cell Γ Ξ K.group t g := by
    constructor
    · rintro ⟨a,ha,b,hb,u,hu,e⟩
      refine ⟨a,ha,b,hb,_,show t⁻¹*u*(t⁻¹)⁻¹ ∈ K.group from hu,?_⟩
      simpa [mul_assoc] using congrArg (fun z => z*t) e
    · rintro ⟨a,ha,b,hb,u,hu,rfl⟩
      refine ⟨a,ha,b,hb,t*u*t⁻¹,?_,by simp [mul_assoc]⟩
      change t⁻¹*(t*u*t⁻¹)*(t⁻¹)⁻¹ ∈ K.group
      simpa [mul_assoc]
  by_cases e : cell Γ Ξ K.group t g
  · exact (ite_eq_left (h.mpr e)).trans (ite_eq_left e).symm
  · exact (ite_eq_right (mt h.mp e)).trans (ite_eq_right e).symm
