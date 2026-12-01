import Lib.CM.Integrality.RaynaudKernelCharacters
import Lib.CM.Integrality.RaynaudFundamentalCharacter
import Lib.GroupScheme.Raynaud.AffineVector
import Lib.GroupScheme.Raynaud.CarryFreeSum

/-! # Rank-one components and carry-free units on a finite flat vector scheme

The Fourier projectors and constants are those of Raynaud's algebraic
presentation. On the original local coefficient ring the functorial vector
scheme supplies its bialgebra action and all augmented character bases.
Hensel lifting supplies the character used to compute the carry-free units.
-/

noncomputable section

namespace New.Raynaud

open CategoryTheory New IsLocalRing Module
open scoped Classical BigOperators

variable {F R : Type} [Field F] [Fintype F] [CommRing R]

private theorem card_sub_one_unit [IsLocalRing R] (ι : F →+* ResidueField R) :
    IsUnit ((Fintype.card F : R) - 1) := by
  rw [← _root_.Raynaud.card_units_cast]
  exact isUnit_card_units_of_embedding ι

/-- A single integral character of this residue embedding works for all digit
vectors. Its Fourier coefficients have the required factorial residues and
are units on every nonempty carry-free monomial. -/
theorem exists_fundamental_carryFree_units [IsDomain R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (ι : F →+* ResidueField R)
    (card : Fintype.card F = p ^ r) :
    ∃ χ : MulChar F R, (∀ x, residue R (χ x) = ι x) ∧ ∀ (a : Fin r → ℕ),
      (∀ i, a i ≤ p - 1) → (∃ i, a i ≠ 0) →
        residue R (_root_.Raynaud.fourierCoeff χ p a) =
          residue R ((∏ i, (a i).factorial : ℕ) : R) ∧ IsUnit (_root_.Raynaud.fourierCoeff χ p a) := by
  obtain ⟨χ, hχ, -⟩ := existsUnique_henselianFundamentalCharacter ι
  refine ⟨χ, hχ, fun a ha hne ↦ ⟨?_, notMem_maximalIdeal.mp ?_⟩⟩
  · exact _root_.Raynaud.mk_fourierCoeff _ χ ι hχ card (card_sub_one_unit ι) a ha hne
  · exact _root_.Raynaud.fourierCoeff_notMem _ (maximalIdeal.isMaximal R).ne_top χ ι hχ card
      (card_sub_one_unit ι) a ha hne

attribute [local instance] ValuationRing.isLocalRing

/-- The actual Fourier component in Raynaud's coordinate algebra is free on one
generator for every augmented character on a finite flat vector scheme of rank
q. The scalar action and the counit are the scheme's own morphisms. -/
theorem affine_component_basis [IsDomain R] [ValuationRing R] [CharZero R]
    (C : CommAlgCat R) [Module.Finite R C] [Module.Flat R C]
    [AddObj (specOver R C)] [ModuleObj F (specOver R C)]
    (rank : finrank R C = Fintype.card F) (ι : F →+* ResidueField R) (χ : MulChar F R) :
    letI := affineBialgebra R C
    Nonempty (Basis Unit R ((affineVectorSpaceAction (F := F) R C).component χ)) := by
  let := affineBialgebra R C
  let V := affineVectorSpaceAction (F := F) R C
  obtain ⟨ε, act, hε, ha, bases⟩ := exists_vectorScheme_character_bases R F rank
  apply bases χ (V.component χ)
  intro y
  have he : ε = affineCounit R C := specOver.map_bijective.injective (by rw [hε, spec_affineCounit])
  have hs (u : Fˣ) : act u = affineScalar R C (u : F) :=
    specOver.map_bijective.injective ((ha u).trans (spec_affineScalar R C (u : F)).symm)
  rw [V.mem_component_iff (card_sub_one_unit ι), _root_.Raynaud.mem_augmentation, he]
  simp only [hs, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

end New.Raynaud
