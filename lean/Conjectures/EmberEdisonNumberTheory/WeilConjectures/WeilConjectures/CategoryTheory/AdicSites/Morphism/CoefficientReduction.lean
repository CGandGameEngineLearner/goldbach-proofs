/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientTensor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.ExtensionTensorComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ConstantCompletionCore
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatFixedTensorTriangulated
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison

/-!
# Derived reduction by tensoring with a K-flat resolution

Source: Stacks Project, Tags 06YY and 0657.

Let `T` be a site and `N` a K-flat complex of `A`-module sheaves with a quasi-isomorphism
`N → A/I^(n+1)`. Tensoring with `N` preserves quasi-isomorphisms, so it descends to the
derived category, and the result is canonically isomorphic to the derived reduction
`K ↦ K ⊗^L_A A/I^(n+1)` given by derived scalar extension to `A/I^(n+1)` followed by
restriction of scalars. On K-flat complexes the isomorphism is the explicit composite of the
augmentation, the single-complex identification and `M ⊗ A/I^(n+1) ≅ res(change M)`.

## Main definitions

- `Site.moduleReduction`: scalar extension to `A/I^(n+1)` followed by restriction.
- `Site.tensorQuotientIso`: `M ⊗ A/I^(n+1) ≅ res(change M)`.
- `Site.coefficientReduction`: the derived functor of tensoring with `N`.
- `Site.coefficientReductionIso`: its identification with derived reduction.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.AdicSites

variable (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)

/-- Scalar extension of `A`-module sheaves to `A/I^(n+1)`, followed by restriction. -/
abbrev Site.moduleReduction : T.modules A ⥤ T.modules A :=
  ConstantCompletion.change (ConstantCompletion.quotient T.topology A I n) ⋙
    ConstantCompletion.res (ConstantCompletion.quotient T.topology A I n)

/-- The canonical isomorphism `A/I^(n+1) ⊗ M ≅ res(change M)` of a single module, sending
`b ⊗ m` to `b(1 ⊗ m)`. -/
def Site.quotientTensorComponent (M : T.modules A) :
    (SheafOfModules.monoidalCategory (T.ring A)).tensorObj (T.quotientModule A I n) M ≅
      (T.moduleReduction A I n).obj M :=
  (SheafOfModules.exists_extensionTensorComparison
    (ConstantCompletion.quotient T.topology A I n) M).choose

/-- On pure tensors, `Site.quotientTensorComponent` is the scalar-extension insertion. -/
theorem Site.quotientTensorComponent_pure (M : T.modules A) (U : T.objectsᵒᵖ)
    (s : (ConstantCompletion.finite T.topology A I n).obj.obj U) (m : M.val.obj U) :
    (T.quotientTensorComponent A I n M).hom.val.app U
        (SheafOfModules.RingedTensor.pure (T.ring A) (T.quotientModule A I n) M U s m) =
      ConstantCompletion.tensorSection (ConstantCompletion.quotient T.topology A I n) M U s m :=
  (SheafOfModules.exists_extensionTensorComparison
    (ConstantCompletion.quotient T.topology A I n) M).choose_spec U s m

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- `Site.quotientTensorComponent` is natural in the module. -/
theorem Site.quotientTensorComponent_naturality {M M' : T.modules A} (f : M ⟶ M') :
    (SheafOfModules.monoidalCategory (T.ring A)).whiskerLeft (T.quotientModule A I n) f ≫
        (T.quotientTensorComponent A I n M').hom =
      (T.quotientTensorComponent A I n M).hom ≫ (T.moduleReduction A I n).map f := by
  let := SheafOfModules.monoidalCategory (T.ring A)
  let N := T.quotientModule A I n
  apply SheafOfModules.RingedTensor.pure_hom_ext (T.ring A) N M
  intro U s m
  change (T.quotientTensorComponent A I n M').hom.val.app U
      ((MonoidalCategory.whiskerLeft N f).val.app U
        (SheafOfModules.RingedTensor.pure (T.ring A) N M U s m)) =
    ((ConstantCompletion.res (ConstantCompletion.quotient T.topology A I n)).map
      ((ConstantCompletion.change (ConstantCompletion.quotient T.topology A I n)).map f)).val.app U
      ((T.quotientTensorComponent A I n M).hom.val.app U
        (SheafOfModules.RingedTensor.pure (T.ring A) N M U s m))
  rw [← MonoidalCategory.id_tensorHom, SheafOfModules.RingedTensor.pure_map]
  change (T.quotientTensorComponent A I n M').hom.val.app U
      (SheafOfModules.RingedTensor.pure (T.ring A) N M' U s (f.val.app U m)) = _
  rw [quotientTensorComponent_pure, quotientTensorComponent_pure]
  exact (ConstantCompletion.tensorSection_map _ f U s m).symm

/-- The canonical isomorphism `A/I^(n+1) ⊗ M ≅ res(change M)`, natural in `M`. -/
def Site.quotientTensorLeftIso :
    letI := SheafOfModules.monoidalCategory (T.ring A)
    MonoidalCategory.tensorLeft (T.quotientModule A I n) ≅ T.moduleReduction A I n :=
  NatIso.ofComponents (T.quotientTensorComponent A I n)
    (T.quotientTensorComponent_naturality A I n)

/-- The canonical isomorphism `M ⊗ A/I^(n+1) ≅ res(change M)`, sending `m ⊗ b` to `b(1 ⊗ m)`. -/
def Site.tensorQuotientIso :
    (T.tensor A).flip.obj (T.quotientModule A I n) ≅ T.moduleReduction A I n :=
  letI := SheafOfModules.monoidalCategory (T.ring A)
  letI := SheafOfModules.symmetricCategory (T.ring A)
  (BraidedCategory.tensorLeftIsoTensorRight (T.quotientModule A I n)).symm ≪≫
    T.quotientTensorLeftIso A I n

/-- On K-flat complexes, derived scalar extension to `A/I^(n+1)` is computed by scalar
extension. -/
def Site.extendComparisonIso (X : CochainComplex (T.modules A) ℤ)
    (hX : X.IsKFlatIndependentCoefficients) :
    (T.finiteReduction A I n).obj (DerivedCategory.Q.obj X) ≅
      DerivedCategory.Q.obj (((ConstantCompletion.change
        (ConstantCompletion.quotient T.topology A I n)).mapHomologicalComplex (.up ℤ)).obj X) :=
  haveI : IsIso ((ConstantCompletion.extendComparison
      (ConstantCompletion.quotient T.topology A I n)).app X) :=
    (ConstantCompletion.derivedExtension _).computation X
      ((CochainComplex.isKFlatIndependentCoefficients_iff_isKFlat X).1 hX)
  asIso ((ConstantCompletion.extendComparison
    (ConstantCompletion.quotient T.topology A I n)).app X)

/-- The underlying map of `Site.extendComparisonIso` is the derived comparison. -/
theorem Site.extendComparisonIso_hom (X : CochainComplex (T.modules A) ℤ)
    (hX : X.IsKFlatIndependentCoefficients) :
    (T.extendComparisonIso A I n X hX).hom = (ConstantCompletion.extendComparison
      (ConstantCompletion.quotient T.topology A I n)).app X :=
  rfl

/-- Tensoring a quasi-isomorphism with a K-flat complex `N` on the right gives a
quasi-isomorphism. -/
theorem Site.quasiIso_tensor_flip_map (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients) {X Y : CochainComplex (T.modules A) ℤ}
    (f : X ⟶ Y) [QuasiIso f] :
    QuasiIso (((T.tensor A).map₂CochainComplex.flip.obj N).map f) :=
  (SheafOfModules.KFlatFixedTensor.tensor_quasiIso (T.ring A) N hN f inferInstance).2

/-- Tensoring a quasi-isomorphism with a K-flat complex `X` on the left gives a
quasi-isomorphism. -/
theorem Site.quasiIso_tensor_map (X : CochainComplex (T.modules A) ℤ)
    (hX : X.IsKFlatIndependentCoefficients) {Y Z : CochainComplex (T.modules A) ℤ}
    (f : Y ⟶ Z) [QuasiIso f] :
    QuasiIso (((T.tensor A).map₂CochainComplex.obj X).map f) :=
  (SheafOfModules.KFlatFixedTensor.tensor_quasiIso (T.ring A) X hX f inferInstance).1

/-- Tensoring with a K-flat complex `N` inverts quasi-isomorphisms after localization. -/
theorem Site.tensor_flip_inverts (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients) :
    (HomologicalComplex.quasiIso (T.modules A) (.up ℤ)).IsInvertedBy
      ((T.tensor A).map₂CochainComplex.flip.obj N ⋙ DerivedCategory.Q) := by
  intro X Y f hf
  have : QuasiIso f := hf
  have := T.quasiIso_tensor_flip_map A N hN f
  dsimp only [Functor.comp_map]
  infer_instance

/-- The derived functor of tensoring with a K-flat complex `N`. -/
def Site.coefficientReduction (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients) : T.derived A ⥤ T.derived A :=
  Localization.lift ((T.tensor A).map₂CochainComplex.flip.obj N ⋙ DerivedCategory.Q)
    (T.tensor_flip_inverts A N hN) DerivedCategory.Q

/-- The derived functor of tensoring with `N` is computed on every complex by the total
tensor product with `N`. -/
def Site.coefficientReductionFactors (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients) :
    DerivedCategory.Q ⋙ T.coefficientReduction A N hN ≅
      (T.tensor A).map₂CochainComplex.flip.obj N ⋙ DerivedCategory.Q :=
  Localization.fac _ (T.tensor_flip_inverts A N hN) _

/-- The comparison of derived reduction followed by restriction with scalar extension followed
by restriction on complexes. -/
abbrev Site.finiteReductionComparison :
    DerivedCategory.Q ⋙ T.finiteReduction A I n ⋙ T.finiteRestriction A I n ⟶
      ((ConstantCompletion.change (ConstantCompletion.quotient T.topology A I n)
        ).mapHomologicalComplex (.up ℤ) ⋙ ConstantCompletion.Q _) ⋙
          T.finiteRestriction A I n :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
    (ConstantCompletion.extendComparison (ConstantCompletion.quotient T.topology A I n))
    (T.finiteRestriction A I n)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Derived reduction followed by restriction is the left derived functor of scalar extension
followed by restriction, with the comparison of derived scalar extension. -/
theorem Site.finiteReductionRestriction_isLeftDerivedFunctor :
    (T.finiteReduction A I n ⋙ T.finiteRestriction A I n).IsLeftDerivedFunctor
      (T.finiteReductionComparison A I n)
      (HomologicalComplex.quasiIso (T.modules A) (.up ℤ)) := by
  refine resolving_left_universal (M := T.modules A) _ _
    (fun X ↦ X.IsKFlatIndependentCoefficients) (fun X ↦ ?_) _ (fun X hX ↦ ?_)
  · obtain ⟨K, f, hK, -, hf, -⟩ :=
      CochainComplex.exists_isKFlatResolutionIndependentCoefficients X
    exact ⟨K, f, hK, hf⟩
  · rw [NatTrans.comp_app, Functor.whiskerRight_app]
    exact IsIso.comp_isIso' inferInstance
      ((T.finiteRestriction A I n).mapIso (T.extendComparisonIso A I n X hX)).isIso_hom

/-- The augmentation `X ⊗ N → X ⊗ A/I^(n+1) ≅ res(change X)` on complexes. -/
def Site.coefficientAugmentation (N : CochainComplex (T.modules A) ℤ)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n)) :
    (T.tensor A).map₂CochainComplex.flip.obj N ⟶
      (ConstantCompletion.change
          (ConstantCompletion.quotient T.topology A I n)).mapHomologicalComplex (.up ℤ) ⋙
        (ConstantCompletion.res
          (ConstantCompletion.quotient T.topology A I n)).mapHomologicalComplex (.up ℤ) :=
  (T.tensor A).map₂CochainComplex.flip.map a ≫
    (CochainComplex.map₂HomologicalComplexFlipObjSingleIso (T.tensor A) _).hom ≫
    (NatIso.mapHomologicalComplex (T.tensorQuotientIso A I n) (.up ℤ)).hom

/-- The comparison of tensoring with `N` with derived reduction, on complexes. -/
def Site.coefficientComparison (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n)) :
    DerivedCategory.Q ⋙ T.coefficientReduction A N hN ⟶
      ((ConstantCompletion.change (ConstantCompletion.quotient T.topology A I n)
        ).mapHomologicalComplex (.up ℤ) ⋙ ConstantCompletion.Q _) ⋙
          T.finiteRestriction A I n :=
  (T.coefficientReductionFactors A N hN).hom ≫
    Functor.whiskerRight (T.coefficientAugmentation A I n N a) DerivedCategory.Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (ConstantCompletion.resFactors _).hom ≫
    (Functor.associator _ _ _).inv

/-- The comparison map from tensoring with `N` to derived reduction. -/
def Site.coefficientReductionHom (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n)) :
    T.coefficientReduction A N hN ⟶ T.finiteReduction A I n ⋙ T.finiteRestriction A I n :=
  haveI := T.finiteReductionRestriction_isLeftDerivedFunctor A I n
  (T.finiteReduction A I n ⋙ T.finiteRestriction A I n).leftDerivedLift
    (T.finiteReductionComparison A I n)
    (HomologicalComplex.quasiIso (T.modules A) (.up ℤ)) _
    (T.coefficientComparison A I n N hN a)

/-- On a K-flat complex, `Site.coefficientReductionHom` is the comparison on complexes
followed by the inverse of the computation of derived scalar extension. -/
theorem Site.coefficientReductionHom_app (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n))
    (X : CochainComplex (T.modules A) ℤ) (hX : X.IsKFlatIndependentCoefficients) :
    (T.coefficientReductionHom A I n N hN a).app (DerivedCategory.Q.obj X) =
      (T.coefficientComparison A I n N hN a).app X ≫
        (T.finiteRestriction A I n).map (T.extendComparisonIso A I n X hX).inv := by
  have := T.finiteReductionRestriction_isLeftDerivedFunctor A I n
  rw [← Functor.leftDerived_fac_app _ (T.finiteReductionComparison A I n)
    (HomologicalComplex.quasiIso (T.modules A) (.up ℤ)) _
    (T.coefficientComparison A I n N hN a) X]
  rw [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Category.id_comp, Category.assoc, ← Functor.map_comp,
    ← T.extendComparisonIso_hom A I n X hX,
    Iso.hom_inv_id, Functor.map_id]
  exact (Category.comp_id _).symm

/-- `Site.coefficientReductionHom` is invertible on K-flat complexes. -/
theorem Site.isIso_coefficientReductionHom_app (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n))
    [QuasiIso a] (X : CochainComplex (T.modules A) ℤ) (hX : X.IsKFlatIndependentCoefficients) :
    IsIso ((T.coefficientReductionHom A I n N hN a).app (DerivedCategory.Q.obj X)) := by
  rw [T.coefficientReductionHom_app A I n N hN a X hX]
  have := T.quasiIso_tensor_map A X hX a
  dsimp only [coefficientComparison, coefficientAugmentation, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.flip_map_app, Functor.map_comp]
  infer_instance

/-- `Site.coefficientReductionHom` is an isomorphism. -/
theorem Site.isIso_coefficientReductionHom (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n))
    [QuasiIso a] : IsIso (T.coefficientReductionHom A I n N hN a) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro D
  obtain ⟨K, f, hK, -, hf, -⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients (DerivedCategory.Q.objPreimage D)
  rw [← NatTrans.isIso_app_iff_of_iso _
    (asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso D)]
  exact T.isIso_coefficientReductionHom_app A I n N hN a K hK

/-- Tensoring with a K-flat resolution `N` of `A/I^(n+1)` computes the derived reduction. -/
def Site.coefficientReductionIso (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n))
    [QuasiIso a] :
    T.coefficientReduction A N hN ≅ T.finiteReduction A I n ⋙ T.finiteRestriction A I n :=
  haveI := T.isIso_coefficientReductionHom A I n N hN a
  asIso (T.coefficientReductionHom A I n N hN a)

/-- On a K-flat complex `X`, the identification of `Site.coefficientReductionIso` is the
augmentation `X ⊗ N → X ⊗ A/I^(n+1)` followed by `X ⊗ A/I^(n+1) ≅ res(change X)` and the
computation of derived scalar extension on K-flat complexes. -/
theorem Site.coefficientReductionIso_hom_app (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n))
    [QuasiIso a] (X : CochainComplex (T.modules A) ℤ)
    (hX : X.IsKFlatIndependentCoefficients) :
    (T.coefficientReductionIso A I n N hN a).hom.app (DerivedCategory.Q.obj X) =
      (T.coefficientReductionFactors A N hN).hom.app X ≫
        DerivedCategory.Q.map (((T.tensor A).map₂CochainComplex.obj X).map a) ≫
        DerivedCategory.Q.map
          (CochainComplex.mapBifunctorSingle₂Iso (T.tensor A) _ X).hom ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (T.tensorQuotientIso A I n) (.up ℤ)).hom.app X) ≫
        (ConstantCompletion.resFactors (ConstantCompletion.quotient T.topology A I n)).hom.app
          (((ConstantCompletion.change (ConstantCompletion.quotient T.topology A I n)
            ).mapHomologicalComplex (.up ℤ)).obj X) ≫
        (T.finiteRestriction A I n).map (T.extendComparisonIso A I n X hX).inv := by
  rw [coefficientReductionIso, asIso_hom, T.coefficientReductionHom_app A I n N hN a X hX]
  simp [coefficientComparison, coefficientAugmentation]

end CategoryTheory.AdicSites
