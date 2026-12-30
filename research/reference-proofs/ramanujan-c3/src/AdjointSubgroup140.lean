import PairedEmbedding140
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


variable {L : Type} [Group L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ))

def adjointSource (H : Subgroup L) : Subgroup L where
  carrier := {x | ∃ y ∈ H, ρ y = (ρ x)ᴴ}
  one_mem' := ⟨1,H.one_mem,by simp⟩
  mul_mem' := by
    rintro a b ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact ⟨v*u,H.mul_mem hv hu,by rw [map_mul,map_mul,he,hf,conjTranspose_mul]⟩
  inv_mem' := by
    rintro a ⟨u,hu,he⟩
    refine ⟨u⁻¹,H.inv_mem hu,?_⟩
    apply left_inv_eq_right_inv (a := ρ u)
    · rw [← map_mul,inv_mul_cancel,map_one]
    rw [he,← conjTranspose_mul,← map_mul,inv_mul_cancel,map_one,conjTranspose_one]

theorem adjoint_image (B : DualFrame W (Fin m → ℂ)) (E : (End ℂ (Fin m → ℂ)) ≃ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ))
    (h : B.G ≤ adjointSource (E.toAlgHom.toMonoidHom.comp (Units.coeHom _)) B.G) :
    StarImage B E := by
  intro g
  obtain ⟨y,hy,hg⟩ := h g.property
  exact ⟨⟨y,hy⟩,hg⟩

#print axioms adjoint_image
