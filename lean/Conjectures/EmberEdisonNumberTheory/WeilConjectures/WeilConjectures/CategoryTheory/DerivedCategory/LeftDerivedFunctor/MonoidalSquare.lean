/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMateArrow
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalOfIso

/-!
# Squares of left derived functors compatible with the tensor comparisons

Consider a square of strong monoidal functors `F₁ : C ⥤ D`, `F₂ : D ⥤ E`, `G₁ : C ⥤ D'`,
`G₂ : D' ⥤ E` with a monoidal isomorphism `τ : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂`, the functors being left
derivable with tensor comparisons (`CategoryTheory.Functor.leftDerivedTensorComparison`) but not
necessarily exact. An isomorphism `α : LF₁ ⋙ LF₂ ≅ LG₁ ⋙ LG₂` induced by `τ` through the counits
is compatible, in the sense of `CategoryTheory.Adjunction.ComparisonCompatible`, with the tensor
comparisons of `LG₁` and `LF₂` and the tensor isomorphisms of `LG₂` and `LF₁`
(`CategoryTheory.Functor.comparisonCompatible_leftDerivedTensorComparison_of_counit`).

This is the input needed to transport the right adjoint projection map of `LG₁` along `LF₁` and
`LG₂` (`CategoryTheory.Adjunction.arrowIsoRightAdjointProjectionMap`), for instance the projection
map of a derived direct image along a derived extension of scalars which is not exact.

## Main results

- `CategoryTheory.Functor.comparisonCompatible_leftDerivedTensorComparison_of_counit`: the
  compatibility of `α` with the tensor comparisons.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u u₁ u₂ u₃ u₄

open CategoryTheory Abelian Limits MonoidalCategory DerivedCategory

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D]
  {D' : Type u₃} [Category.{u + 1} D'] [Abelian D'] [IsGrothendieckAbelian.{u + 1} D']
  [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalClosed D'] [BraidedCategory D']
  [HasFunctorialFlatResolution D']
  {E : Type u₄} [Category.{u + 1} E] [Abelian E] [IsGrothendieckAbelian.{u + 1} E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalClosed E] [BraidedCategory E]
  [HasFunctorialFlatResolution E]

/-- Let `τ : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` be a monoidal isomorphism, `α : LF₁ ⋙ LF₂ ≅ LG₁ ⋙ LG₂` an
isomorphism whose inverse is induced by `τ⁻¹` through the counits, and
`β : LF₁ ⋙ LF₂ ⟶ L(F₁ ⋙ F₂)` an isomorphism compatible with the counits. Then `α` is compatible
with the tensor comparisons of `LG₁` and `LF₂` and the tensor isomorphisms of `LG₂` and `LF₁`:
the two composites `LG₂(LG₁(K ⊗ᴸ M)) ⟶ LG₂LG₁K ⊗ᴸ LG₂LG₁M` agree up to `α`. The functors need not
be exact. -/
theorem comparisonCompatible_leftDerivedTensorComparison_of_counit
    (F₁ : C ⥤ D) [F₁.Additive] [F₁.PreservesKFlatQuasiIso] [F₁.PreservesFlat]
    [F₁.IsLeftAdjoint] [F₁.Monoidal]
    (F₂ : D ⥤ E) [F₂.Additive] [F₂.PreservesKFlatQuasiIso] [F₂.PreservesFlat]
    [F₂.IsLeftAdjoint] [F₂.Monoidal]
    (G₁ : C ⥤ D') [G₁.Additive] [G₁.PreservesKFlatQuasiIso] [G₁.PreservesFlat]
    [G₁.IsLeftAdjoint] [G₁.Monoidal]
    (G₂ : D' ⥤ E) [G₂.Additive] [G₂.PreservesKFlatQuasiIso] [G₂.PreservesFlat]
    [G₂.IsLeftAdjoint] [G₂.Monoidal] [(F₁ ⋙ F₂).PreservesKFlatQuasiIso]
    (τ : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) [NatTrans.IsMonoidal τ.hom]
    (α : F₁.leftDerivedFunctor ⋙ F₂.leftDerivedFunctor ≅
      G₁.leftDerivedFunctor ⋙ G₂.leftDerivedFunctor)
    (β : F₁.leftDerivedFunctor ⋙ F₂.leftDerivedFunctor ⟶ (F₁ ⋙ F₂).leftDerivedFunctor)
    [IsIso β]
    (hα : ∀ X, α.inv.app (Qh.obj X) ≫
        F₂.leftDerivedFunctor.map (F₁.leftDerivedFunctorCounit.app X) ≫
          F₂.leftDerivedFunctorCounit.app ((F₁.mapHomotopyCategory (.up ℤ)).obj X) =
      G₂.leftDerivedFunctor.map (G₁.leftDerivedFunctorCounit.app X) ≫
        G₂.leftDerivedFunctorCounit.app ((G₁.mapHomotopyCategory (.up ℤ)).obj X) ≫
          Qh.map ((NatTrans.mapHomotopyCategory τ.inv (.up ℤ)).app X))
    (hβ : ∀ X, β.app (Qh.obj X) ≫ (F₁ ⋙ F₂).leftDerivedFunctorCounit.app X =
      F₂.leftDerivedFunctor.map (F₁.leftDerivedFunctorCounit.app X) ≫
        F₂.leftDerivedFunctorCounit.app ((F₁.mapHomotopyCategory (.up ℤ)).obj X) ≫
          Qh.map ((mapHomotopyCategoryCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).hom.app X)) :
    Adjunction.ComparisonCompatible α G₁.leftDerivedTensorComparison
      F₂.leftDerivedTensorComparison (asIso G₂.leftDerivedTensorComparison)
      (asIso F₁.leftDerivedTensorComparison) := by
  have : NatTrans.IsMonoidal τ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal τ.inv)
  exact Adjunction.ComparisonCompatible.of_symm _ _ _ _ _ fun a b ↦
    map_leftDerivedTensorComparison_comp_eq_of_counit_of_iso F₁ F₂ G₁ G₂ τ.symm α.symm β hα hβ
      a b

end CategoryTheory.Functor
