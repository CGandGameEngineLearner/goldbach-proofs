import ImageTest140
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

attribute [local instance] analytic analytic_group analytic_t2

variable (B : DualFrame W (Fin m → ℂ)) (E : (End ℂ (Fin m → ℂ)) ≃ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ))

def adjHomeo (d : ℕ) : (Matrix (Fin d) (Fin d) ℂ) ≃ₜ (Matrix (Fin d) (Fin d) ℂ) where
  toFun X := Xᴴ
  invFun X := Xᴴ
  left_inv := conjTranspose_conjTranspose
  right_inv := conjTranspose_conjTranspose
  continuous_toFun := by change Continuous (star : (Matrix (Fin d) (Fin d) ℂ) → (Matrix (Fin d) (Fin d) ℂ));exact continuous_star
  continuous_invFun := by change Continuous (star : (Matrix (Fin d) (Fin d) ℂ) → (Matrix (Fin d) (Fin d) ℂ));exact continuous_star

def coordHomeo : ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) ≃ₜ (Matrix (Fin d) (Fin d) ℂ) :=
  (LinearMap.toContinuousLinearMap.symm.trans E.toLinearEquiv).toContinuousLinearEquiv.toHomeomorph

theorem paired_embedding : Topology.IsClosedEmbedding (paired (imageRep B E)) := by
  let e := coordHomeo E
  let f := MulOpposite.opHomeomorph.symm.trans (e.trans (adjHomeo d))
  have hi := (closed_op m).comp (group_closed B).isClosedEmbedding_subtypeVal
  exact (e.isClosedEmbedding.prodMap f.isClosedEmbedding).comp
    (Units.isClosedEmbedding_embedProduct.comp hi)

def AdjointBasis (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ E : (End ℂ (Fin m → ℂ)) ≃ₐ[ℂ] (Matrix (Fin m) (Fin m) ℂ), StarImage B E

theorem polar_of_adjoint (h : AdjointBasis B) : PolarModel B.G := by
  obtain ⟨e,he⟩ := h
  exact ⟨_,_,paired_embedding B e,image_polar B e he⟩

#print axioms polar_of_adjoint
