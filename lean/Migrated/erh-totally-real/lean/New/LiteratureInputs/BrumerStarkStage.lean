import New.LiteratureInputs.BrumerStarkCofinal

/-! # The actual odd-prime stages used by the ERH endpoint

This module proves the universal stage adapter, with the field instances taken
from the original Parameters tower. It introduces no literature axiom.
-/
noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer NumberField Polynomial

theorem oddRayClassSpecializations_of_fullRayGroupRing
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (h : ∀ (P : Parameters k) (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      ∀ D : LayerRibetDatum (p := ℓ) (E := P.E s) (b := b),
      D.thetaSharp ∈ New.Selmer.fitt
        (MonoidAlgebra ℤ_[ℓ]
          (cyclotomicCharMod (Γ := Gal(Ω / P.E s)) Ω (ℓ ^ b)).range)
        (FullDualTensorModule (ℓ := ℓ) (b := b) D.q ℤ_[ℓ])) :
    OddRayClassSpecializations k := by
  intro P s ℓ _ hℓ b
  apply rayClassFittingSpecialization_of_fullRayDual
  intro D
  apply fullRayDualFitting_polynomial D.q ℤ_[ℓ] D.gal D.order
    D.positive D.generates D.order_iff
  change New.Selmer.evalGen ℤ_[ℓ] D.generator D.polynomial ∈ _
  rw [D.eval_polynomial]
  exact h P s ℓ hℓ b D

/-- The original stages satisfy the unramified-CM hypothesis used in the
literal layer specialization; this is supplied by the existing tower. -/
theorem stage_hasUnitSubStar
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) : HasUnitSubStar (P.E s) :=
  inferInstance

end ERH.LiteratureInputs
