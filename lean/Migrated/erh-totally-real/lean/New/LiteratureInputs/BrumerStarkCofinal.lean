import New.LiteratureInputs.FullDualTensor
import New.LiteratureInputs.BrumerStark
import New.Congruences.FirstOrder.RibetLayerGenerator

/-! # Cofinal specialization of the full ray-class dual

This file has no axioms. It proves the finite-depth endpoint from Fitting
membership on the full Pontryagin dual. The latter is a receiving interface
for the literal group-ring theorem, not an additional literature assumption.
-/
noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer New.BrumerStark NumberField Polynomial

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]

/-- The full source dual surjects equivariantly onto the exact bounded module
at cofinally many depths. In particular no submodule-to-Fitting inference is used. -/
theorem rayClassFittingSpecialization_of_fullRayDual
    (h : ∀ D : LayerRibetDatum (p := ℓ) (E := E) (b := b),
      D.polynomial ∈ New.Selmer.fitt ℤ_[ℓ][X]
        (Module.AEval' (tensorEnd ℤ_[ℓ]
          (layerRayPontryaginConj (ℓ := ℓ) (b := b) D.q D.gal))) ⊔
          Ideal.span {(X ^ D.order - 1 : ℤ_[ℓ][X])}) :
    RayClassFittingSpecialization ℓ E b := by
  intro _ η hη q q₀ hq₁ hq₂ hlarge hq z hz θ hθ B₀
  obtain ⟨B, hB, t, ht, hcop, hexp⟩ :=
    exists_layerRayClass_primaryExponent (ℓ := ℓ) (b := b) q B₀
  have : NeZero (ℓ ^ B * t) :=
    ⟨Nat.ne_of_gt (Nat.mul_pos (pow_pos (Fact.out : ℓ.Prime).pos B) ht)⟩
  refine ⟨B, hB, ?_⟩
  intro g m hm hgen hord _
  let D : LayerRibetDatum (p := ℓ) (E := E) (b := b) :=
    ⟨η, hη, q, q₀, hq₁, hq₂, hlarge, hq, z, hz, θ, hθ, g, m, hm, hgen, hord⟩
  exact (sup_le_sup_right
    (fitt_fullRayDual_le_bounded (ℓ := ℓ) (b := b) (B := B) q hcop hexp hq g) _)
      (h D)

/-- The class-field receiver retains the original field, layer and polynomial. -/
theorem strongBrumerStark_of_fullRayDual
    (h : ∀ D : LayerRibetDatum (p := ℓ) (E := E) (b := b),
      D.polynomial ∈ New.Selmer.fitt ℤ_[ℓ][X]
        (Module.AEval' (tensorEnd ℤ_[ℓ]
          (layerRayPontryaginConj (ℓ := ℓ) (b := b) D.q D.gal))) ⊔
          Ideal.span {(X ^ D.order - 1 : ℤ_[ℓ][X])}) :
    StrongBrumerStarkStatement ℓ E b :=
  strongBrumerStark_of_rayClassFittingSpecialization
    (rayClassFittingSpecialization_of_fullRayDual h)

/-- The actual full group-ring statement gives the desired odd endpoint.
The only premise here is the full-dual Fitting membership; all cofinal bounds,
finite-primary projections and cyclic polynomial identifications are proved. -/
theorem strongBrumerStark_of_fullRayGroupRing
    (h : ∀ D : LayerRibetDatum (p := ℓ) (E := E) (b := b),
      D.thetaSharp ∈ New.Selmer.fitt
        (MonoidAlgebra ℤ_[ℓ]
          (cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (ℓ ^ b)).range)
        (FullDualTensorModule (ℓ := ℓ) (b := b) D.q ℤ_[ℓ])) :
    StrongBrumerStarkStatement ℓ E b := by
  apply strongBrumerStark_of_fullRayDual
  intro D
  apply fullRayDualFitting_polynomial D.q ℤ_[ℓ] D.gal D.order
    D.positive D.generates D.order_iff
  change New.Selmer.evalGen ℤ_[ℓ] D.generator D.polynomial ∈ _
  rw [D.eval_polynomial]
  exact h D

end ERH.LiteratureInputs
