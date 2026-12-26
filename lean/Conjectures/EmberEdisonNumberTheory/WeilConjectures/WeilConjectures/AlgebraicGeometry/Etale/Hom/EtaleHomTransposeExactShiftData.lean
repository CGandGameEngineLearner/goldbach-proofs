/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.Hom.EtaleHomComparisonModels
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Etale.Hom.EtaleHomTransposeExactShiftCore

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open CategoryTheory.Pretriangulated.Opposite Opposite
namespace AlgebraicGeometry.Etale

/-- The normalized shifts and exact functor structures needed by the étale Hom comparison.
See Stacks Project, Tags 08JC and 08J9. -/
theorem etaleHomComparison_reversedExact_shiftData
    {A B : Type (u + 1)} [CommRing A] [CommRing B]
    (X : Scheme.{u}) (φ : A →+* B) (M : DerivedCategoryModule A X) :
    letI := etaleHomScalarCommShift X φ
    ∃ (sA : ((derivedHom (ModuleCat.{u + 1} A) X).flip.obj M).CommShift ℤ)
      (sB : ((derivedHom (ModuleCat.{u + 1} B) X).flip.obj
        ((scalarExtension φ X).obj M)).CommShift ℤ)
      (_chiPhi : (EtaleHomLeft X φ M).CommShift ℤ)
      (_chiPsi : (EtaleHomRight X φ M).CommShift ℤ),
      EtaleHomShiftNormalization (ModuleCat.{u + 1} A) X M sA ∧
      EtaleHomShiftNormalization (ModuleCat.{u + 1} B) X ((scalarExtension φ X).obj M) sB ∧
      (∀ (K : DerivedCategoryModule A X) (n : ℤ),
        ((EtaleHomLeft X φ M).commShiftIso n).hom.app (op K) =
          (scalarExtension φ X).map ((sA.commShiftIso n).hom.app (op K)) ≫
            ((scalarExtension φ X).commShiftIso n).hom.app
              (((derivedHom (ModuleCat.{u + 1} A) X).flip.obj M).obj (op K))) ∧
      (∀ (K : DerivedCategoryModule A X) (n : ℤ),
        ((EtaleHomRight X φ M).commShiftIso n).hom.app (op K) =
          ((derivedHom (ModuleCat.{u + 1} B) X).flip.obj
              ((scalarExtension φ X).obj M)).map
            ((((scalarExtension φ X).commShiftIso (-n)).inv.app K).op) ≫
          (sB.commShiftIso n).hom.app (op ((scalarExtension φ X).obj K))) ∧
      (EtaleHomLeft X φ M).IsTriangulated ∧
      (EtaleHomRight X φ M).IsTriangulated := by
  let := etaleHomScalarCommShift X φ
  obtain ⟨sA, sB, hA, hB, hPsi, hTriA, hTriB⟩ :=
    etaleHomComparison_reversedExact_shiftCore X φ M
  let chiPhi : (EtaleHomLeft X φ M).CommShift ℤ :=
    @Functor.CommShift.comp _ _ _ _ _ _ _ _ ℤ _ _ _ _ sA
      (etaleHomScalarCommShift X φ)
  let chiPsi : (EtaleHomRight X φ M).CommShift ℤ :=
    @Functor.CommShift.comp _ _ _ _ _ _ _ _ ℤ _ _ _ _
      (Pretriangulated.Opposite.commShiftFunctorOpInt (scalarExtension φ X)) sB
  let : (EtaleHomLeft X φ M).CommShift ℤ := chiPhi
  refine ⟨sA, sB, chiPhi, chiPsi, hA, hB, ?_, hPsi, hTriA, hTriB⟩
  intro K n
  exact Functor.commShiftIso_comp_hom_app
    ((derivedHom (ModuleCat.{u + 1} A) X).flip.obj M) (scalarExtension φ X) n (op K)

end AlgebraicGeometry.Etale
