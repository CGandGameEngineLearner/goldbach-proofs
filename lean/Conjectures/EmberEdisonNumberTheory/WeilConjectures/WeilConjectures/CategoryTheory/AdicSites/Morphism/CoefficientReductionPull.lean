/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientReductionPullUnit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.RingedTopoiCanonicalTensorPullback
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ConstantCompletionCore
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Constant.ConstantCompletionInverseImageSupplement

/-!
# Inverse image of derived reduction computed by a K-flat resolution

Source: Stacks Project, Tags 07A4 and 0B56.

Let `f : V → U` be a morphism of sites and `N` a K-flat resolution of `A/I^(n+1)` on `V`.
Then `f^* N` is a resolution of `A/I^(n+1)` on `U`, and inverse image commutes with
tensoring with `N`. Under the identifications of `Site.coefficientReductionIso` this
commutation is the canonical comparison between inverse image and derived reduction.

## Main definitions

- `Morphism.finiteTensorPullComparison`: the canonical comparison
  `f^*(K ⊗^L A/I^(n+1)) ≅ (f^* K) ⊗^L A/I^(n+1)`.
- `Morphism.quotientModulePullIso`: `f^* (A/I^(n+1)) ≅ A/I^(n+1)`.
- `Morphism.pullAugmentation`: the inverse image of an augmentation `N → A/I^(n+1)`.
- `Morphism.complexTensorPullIsoLeft`: `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in `X`.
- `Morphism.coefficientReductionPullIso`: inverse image commutes with tensoring with `N`.

## Main statements

- `Morphism.coefficientReductionIso_pull`: the two commutations agree.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits TwoSquare

namespace CategoryTheory.AdicSites

variable {V U : Site.{u}} (f : Morphism V U) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)

/-- The canonical comparison `f^*(K ⊗^L A/I^(n+1)) ⟶ (f^* K) ⊗^L A/I^(n+1)` of derived
reductions, pasted from the finite inverse-image comparisons. -/
def Morphism.finiteTensorPullComparison :
    (V.finiteReduction A I n ⋙ V.finiteRestriction A I n) ⋙ f.pull A ⟶
      f.pull A ⋙ (U.finiteReduction A I n ⋙ U.finiteRestriction A I n) :=
  TwoSquare.mk _ _ _ _ (f.finitePullIso A I n).inv ≫ₕ
    TwoSquare.mk _ _ _ _ (f.finiteRestrictionPullIso A I n).hom

/-- The inverse image of the quotient `A/I^(n+1)` is the quotient `A/I^(n+1)`. -/
def Morphism.quotientModulePullIso :
    (f.modulePull A).obj (V.quotientModule A I n) ≅ U.quotientModule A I n :=
  (f.modulePull A).mapIso (V.quotientModuleIso A I n) ≪≫
    (f.finiteModuleRestrictionPullIso A I n).app
      ((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)).obj
        (SheafOfModules.unit _)) ≪≫
    (ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)).mapIso
      ((ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).app
        (SheafOfModules.unit _)).symm ≪≫
    (ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)).mapIso
      ((ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n)).mapIso
        (f.unitPullIso A)) ≪≫
    (U.quotientModuleIso A I n).symm

/-- The inverse image `f^* N → A/I^(n+1)` of an augmentation `N → A/I^(n+1)`. -/
def Morphism.pullAugmentation (N : CochainComplex (V.modules A) ℤ)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n)) :
    ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N ⟶
      (HomologicalComplex.single _ (.up ℤ) 0).obj (U.quotientModule A I n) :=
  ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map a ≫
    (HomologicalComplex.singleMapHomologicalComplex (f.modulePull A) (.up ℤ) 0).hom.app _ ≫
      (HomologicalComplex.single _ (.up ℤ) 0).map (f.quotientModulePullIso A I n).hom

instance Morphism.pullAugmentation_quasiIso (N : CochainComplex (V.modules A) ℤ)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n))
    [QuasiIso a] : QuasiIso (f.pullAugmentation A I n N a) := by
  dsimp only [Morphism.pullAugmentation]
  infer_instance

/-- The total-complex comparison `Tot(f^*X ⊗ f^*N) ⟶ f^*Tot(X ⊗ N)`, the signed total of
the inverse module comparisons. -/
def Morphism.complexTensorPullTotal (X N : CochainComplex (V.modules A) ℤ) :
    CochainComplex.mapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) ⟶
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.mapBifunctor X N (V.tensor A)) :=
  letI := SheafOfModules.monoidalCategory (V.ring A)
  letI := SheafOfModules.monoidalCategory (U.ring A)
  letI := SheafOfModules.ringedTensorPreadditive (V.ring A)
  letI := SheafOfModules.ringedTensorPreadditive (U.ring A)
  tensorPullbackTotal (f.modulePull A) (fun M N ↦ f.tensorPullIso A M N)
    (fun a b ↦ by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
      exact f.tensorPullIso_naturality A a b) X N

/-- The total-complex comparison is an isomorphism, since `f^*` preserves coproducts. -/
theorem Morphism.complexTensorPullTotal_isIso (X N : CochainComplex (V.modules A) ℤ) :
    IsIso (f.complexTensorPullTotal A X N) :=
  letI := SheafOfModules.monoidalCategory (V.ring A)
  letI := SheafOfModules.monoidalCategory (U.ring A)
  letI := SheafOfModules.ringedTensorPreadditive (V.ring A)
  letI := SheafOfModules.ringedTensorPreadditive (U.ring A)
  tensorPullbackTotal_isIso _ _ _ (f.modulePush A) (f.moduleAdjunction A) X N

/-- On each summand the total-complex comparison is the inverse module comparison. -/
theorem Morphism.ι_complexTensorPullTotal (X N : CochainComplex (V.modules A) ℤ)
    (p q k : ℤ) (h : p + q = k) :
    CochainComplex.ιMapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) p q k h ≫
      (f.complexTensorPullTotal A X N).f k =
    (f.tensorPullIso A (X.X p) (N.X q)).inv ≫
      (f.modulePull A).map (CochainComplex.ιMapBifunctor X N (V.tensor A) p q k h) := by
  dsimp only [Morphism.complexTensorPullTotal, tensorPullbackTotal, tensorPullbackTotalComponent]
  exact HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

/-- The total-complex comparison is natural in the first variable. -/
theorem Morphism.complexTensorPullTotal_naturality {X X' : CochainComplex (V.modules A) ℤ}
    (g : X ⟶ X') (N : CochainComplex (V.modules A) ℤ) :
    ((U.tensor A).map₂CochainComplex.flip.obj
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)).map
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).map g) ≫
      f.complexTensorPullTotal A X' N =
    f.complexTensorPullTotal A X N ≫ ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
      (((V.tensor A).map₂CochainComplex.flip.obj N).map g) := by
  let := SheafOfModules.monoidalCategory (V.ring A)
  let := SheafOfModules.monoidalCategory (U.ring A)
  let := SheafOfModules.ringedTensorPreadditive (V.ring A)
  let := SheafOfModules.ringedTensorPreadditive (U.ring A)
  have := SheafOfModules.CanonicalTensorPullbackProof.tensorPullbackTotal_naturality
    (f.modulePull A) (fun M N ↦ f.tensorPullIso A M N) (fun a b ↦ by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
      exact f.tensorPullIso_naturality A a b) g (𝟙 N)
  rw [Functor.map_id] at this
  exact this

/-- The total-complex comparison `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in the complex `X`. -/
def Morphism.complexTensorPullIsoLeft (N : CochainComplex (V.modules A) ℤ) :
    (V.tensor A).map₂CochainComplex.flip.obj N ⋙ (f.modulePull A).mapHomologicalComplex (.up ℤ) ≅
      (f.modulePull A).mapHomologicalComplex (.up ℤ) ⋙
        (U.tensor A).map₂CochainComplex.flip.obj
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) :=
  (NatIso.ofComponents (fun X ↦ haveI := f.complexTensorPullTotal_isIso A X N
      @asIso _ _ _ _ (f.complexTensorPullTotal A X N) this)
    (fun g ↦ f.complexTensorPullTotal_naturality A g N)).symm

/-- On each summand `X^p ⊗ N^q` the total-complex comparison is the module comparison. -/
theorem Morphism.ι_complexTensorPullIsoLeft_hom (X N : CochainComplex (V.modules A) ℤ)
    (p q k : ℤ) (h : p + q = k) :
    (f.modulePull A).map (CochainComplex.ιMapBifunctor X N (V.tensor A) p q k h) ≫
        ((f.complexTensorPullIsoLeft A N).hom.app X).f k =
      (f.tensorPullIso A (X.X p) (N.X q)).hom ≫
        CochainComplex.ιMapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) p q k h := by
  have := f.complexTensorPullTotal_isIso A X N
  have h₁ := f.ι_complexTensorPullTotal A X N p q k h
  have h₂ : (f.complexTensorPullTotal A X N).f k ≫ (inv (f.complexTensorPullTotal A X N)).f k =
      𝟙 _ := by
    rw [← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f]
  have key : (f.modulePull A).map (CochainComplex.ιMapBifunctor X N (V.tensor A) p q k h) ≫
      (inv (f.complexTensorPullTotal A X N)).f k =
      (f.tensorPullIso A (X.X p) (N.X q)).hom ≫
        CochainComplex.ιMapBifunctor (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) (U.tensor A) p q k h := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← h₁, Category.assoc, h₂, Category.comp_id]
  exact key

/-- On complexes, inverse image commutes with tensoring with `N`: the composite of the
computations of both derived functors on complexes with the total-complex comparison. -/
def Morphism.coefficientReductionPullIsoQ (N : CochainComplex (V.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)) :
    DerivedCategory.Q ⋙ (V.coefficientReduction A N hN ⋙ f.pull A) ≅
      DerivedCategory.Q ⋙ (f.pull A ⋙ U.coefficientReduction A
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) hN') :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (V.coefficientReductionFactors A N hN) (f.pull A) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (f.modulePull A).mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (f.complexTensorPullIsoLeft A N) DerivedCategory.Q ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (U.coefficientReductionFactors A _ hN').symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (f.modulePull A).mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _

/-- Inverse image commutes with the derived functor of tensoring with `N`. -/
def Morphism.coefficientReductionPullIso (N : CochainComplex (V.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)) :
    V.coefficientReduction A N hN ⋙ f.pull A ≅
      f.pull A ⋙ U.coefficientReduction A (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)
        hN' :=
  (Localization.whiskeringLeftFunctor' DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (.up ℤ)) _).preimageIso
      (f.coefficientReductionPullIsoQ A N hN hN')

/-- On complexes, the commutation of inverse image with tensoring with `N` is the
total-complex comparison. -/
theorem Morphism.coefficientReductionPullIso_hom_app (N : CochainComplex (V.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N))
    (X : CochainComplex (V.modules A) ℤ) :
    (f.coefficientReductionPullIso A N hN hN').hom.app (DerivedCategory.Q.obj X) =
      (f.pull A).map ((V.coefficientReductionFactors A N hN).hom.app X) ≫
        (f.modulePull A).mapDerivedCategoryFactors.hom.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj X) ≫
        DerivedCategory.Q.map ((f.complexTensorPullIsoLeft A N).hom.app X) ≫
        (U.coefficientReductionFactors A _ hN').inv.app
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X) ≫
        (U.coefficientReduction A _ hN').map
          ((f.modulePull A).mapDerivedCategoryFactors.inv.app X) := by
  refine (congr_app ((Localization.whiskeringLeftFunctor' DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (.up ℤ)) _).map_preimage
      (f.coefficientReductionPullIsoQ A N hN hN').hom) X).trans ?_
  simp [Morphism.coefficientReductionPullIsoQ]

/-- On complexes, the derived comparison `f^* ∘ res ≅ res ∘ f^*` is the termwise ordinary
comparison. -/
theorem Morphism.finiteRestrictionPullIso_hom_app_Q
    (Z : CochainComplex (V.modules (quotientRing A I n)) ℤ) :
    (f.pull A).map ((ConstantCompletion.resFactors
        (ConstantCompletion.quotient V.topology A I n)).hom.app Z) ≫
      (f.finiteRestrictionPullIso A I n).hom.app (DerivedCategory.Q.obj Z) ≫
      (U.finiteRestriction A I n).map
        ((f.modulePull (quotientRing A I n)).mapDerivedCategoryFactors.hom.app Z) =
    (f.modulePull A).mapDerivedCategoryFactors.hom.app
        (((ConstantCompletion.res (ConstantCompletion.quotient V.topology A I n)
          ).mapHomologicalComplex (.up ℤ)).obj Z) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (f.finiteModuleRestrictionPullIso A I n).hom (.up ℤ)).app Z) ≫
      (ConstantCompletion.resFactors (ConstantCompletion.quotient U.topology A I n)).hom.app
        (((f.modulePull (quotientRing A I n)).mapHomologicalComplex (.up ℤ)).obj Z) := by
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient V.topology A I n)).1
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient V.topology A I n)).2
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient U.topology A I n)).1
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient U.topology A I n)).2
  exact Functor.mapDerivedCategorySquare_hom_app_Q _ _ _ _
    (f.finiteModuleRestrictionPullIso A I n) Z

/-- The inverse image of the quotient map `A ⟶ A/I^(n+1)` is the quotient map. -/
theorem Morphism.quotientUnit_pull :
    (f.unitPullIso A).inv ≫ (f.modulePull A).map (V.quotientUnit A I n) ≫
      (f.quotientModulePullIso A I n).hom = U.quotientUnit A I n := by
  rw [← cancel_mono (U.quotientModuleIso A I n).hom, U.quotientUnit_quotientModuleIso]
  simp only [Morphism.quotientModulePullIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Functor.map_comp_assoc, V.quotientUnit_quotientModuleIso,
    ← reassoc_of% (finiteModuleUnit_pull f A I n (SheafOfModules.unit _)), Iso.app_inv,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hη := (U.finiteModuleAdjunction A I n).unit.naturality (f.unitPullIso A).hom
  dsimp only [Functor.id_map, Functor.comp_map] at hη
  rw [← hη, Iso.inv_hom_id_assoc]

/-- Inverse image of the right unitor, through the tensor comparison. -/
theorem Morphism.tensorPullIso_unit_inv (M : V.modules A) :
    (f.modulePull A).map ((SheafOfModules.monoidalCategory (V.ring A)).rightUnitor M).inv ≫
        (f.tensorPullIso A M (SheafOfModules.unit _)).hom =
      ((SheafOfModules.monoidalCategory (U.ring A)).rightUnitor _).inv ≫
        ((U.tensor A).obj ((f.modulePull A).obj M)).map (f.unitPullIso A).inv := by
  have h := f.tensorPullIso_unit A M
  rw [← cancel_mono (((U.tensor A).obj ((f.modulePull A).obj M)).map (f.unitPullIso A).hom ≫
    ((SheafOfModules.monoidalCategory (U.ring A)).rightUnitor _).hom), Category.assoc, h,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

/-- The module comparison `f^*(M ⊗ A/I^(n+1)) ≅ f^*M ⊗ A/I^(n+1)` is compatible with the
identifications `M ⊗ A/I^(n+1) ≅ res(change M)` and the inverse image comparisons of scalar
extension and restriction. -/
theorem Morphism.tensorQuotientIso_pull (M : V.modules A) :
    (f.modulePull A).map ((V.tensorQuotientIso A I n).hom.app M) ≫
      (f.finiteModuleRestrictionPullIso A I n).hom.app
        ((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)).obj M) ≫
      (ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)).map
        ((ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).inv.app M) =
    (f.tensorPullIso A M (V.quotientModule A I n)).hom ≫
      ((U.tensor A).obj ((f.modulePull A).obj M)).map (f.quotientModulePullIso A I n).hom ≫
      (U.tensorQuotientIso A I n).hom.app ((f.modulePull A).obj M) := by
  have hσ := V.tensorQuotientIso_unit A I n M
  have : Epi (((SheafOfModules.monoidalCategory (V.ring A)).rightUnitor M).inv ≫
      ((V.tensor A).obj M).map (V.quotientUnit A I n)) := by
    have := V.finiteModuleAdjunction_unit_epi A I n M
    rw [← Category.assoc, ← Iso.app_hom, ← Iso.eq_comp_inv] at hσ
    rw [hσ]
    infer_instance
  rw [← cancel_epi ((f.modulePull A).map
    (((SheafOfModules.monoidalCategory (V.ring A)).rightUnitor M).inv ≫
      ((V.tensor A).obj M).map (V.quotientUnit A I n)))]
  rw [← Functor.map_comp_assoc, Category.assoc, hσ,
    ← reassoc_of% (finiteModuleUnit_pull f A I n M),
    ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hn := f.tensorPullIso_naturality A (𝟙 M) (V.quotientUnit A I n)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hn
  rw [Functor.map_comp, Category.assoc, reassoc_of% hn,
    reassoc_of% (f.tensorPullIso_unit_inv A M),
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
    f.quotientUnit_pull A I n, U.tensorQuotientIso_unit A I n]

/-- `Morphism.tensorQuotientIso_pull`, precomposed with `M ⊗ b` for `b : P ⟶ A/I^(n+1)`. -/
theorem Morphism.tensorQuotientIso_pull_map {M P : V.modules A}
    (b : P ⟶ V.quotientModule A I n) :
    (f.modulePull A).map (((V.tensor A).obj M).map b) ≫
      (f.modulePull A).map ((V.tensorQuotientIso A I n).hom.app M) ≫
      (f.finiteModuleRestrictionPullIso A I n).hom.app
        ((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)).obj M) ≫
      (ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)).map
        ((ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).inv.app M) =
    (f.tensorPullIso A M P).hom ≫
      ((U.tensor A).obj ((f.modulePull A).obj M)).map
        ((f.modulePull A).map b ≫ (f.quotientModulePullIso A I n).hom) ≫
      (U.tensorQuotientIso A I n).hom.app ((f.modulePull A).obj M) := by
  have h := f.tensorPullIso_naturality A (𝟙 M) b
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  rw [f.tensorQuotientIso_pull, reassoc_of% h, Functor.map_comp, Category.assoc]

/-- The complex-level form of `Morphism.tensorQuotientIso_pull`: inverse image of the reduction
of `X ⊗ N` along an augmentation `N → A/I^(n+1)`. -/
theorem Morphism.complexReduction_pull (N : CochainComplex (V.modules A) ℤ)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n))
    (X : CochainComplex (V.modules A) ℤ) :
    ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
        (((V.tensor A).map₂CochainComplex.obj X).map a) ≫
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
        (CochainComplex.mapBifunctorSingle₂Iso (V.tensor A) _ X).hom ≫
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
        ((NatIso.mapHomologicalComplex (V.tensorQuotientIso A I n) (.up ℤ)).hom.app X) ≫
      (NatTrans.mapHomologicalComplex (f.finiteModuleRestrictionPullIso A I n).hom (.up ℤ)).app
        (((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)
          ).mapHomologicalComplex (.up ℤ)).obj X) ≫
      ((ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)
        ).mapHomologicalComplex (.up ℤ)).map
        ((ConstantCompletion.mapComplexSquare (f.modulePull A)
          (ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n))
          (ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n))
          (f.modulePull (quotientRing A I n))
          (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).inv.app
            X) =
    (f.complexTensorPullIsoLeft A N).hom.app X ≫
      ((U.tensor A).map₂CochainComplex.obj
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)).map
          (f.pullAugmentation A I n N a) ≫
      (CochainComplex.mapBifunctorSingle₂Iso (U.tensor A) _
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)).hom ≫
      (NatIso.mapHomologicalComplex (U.tensorQuotientIso A I n) (.up ℤ)).hom.app
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply HomologicalComplex.mapBifunctor.hom_ext_of_map (f.modulePull A)
  intro p q hpq
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Functor.map₂HomologicalComplex_obj_map, ← Functor.map_comp_assoc]
  rw [reassoc_of% f.ι_complexTensorPullIsoLeft_hom A X N p q k hpq,
    HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.ι_mapBifunctorMap_assoc]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  by_cases hq : q = 0
  · subst hq
    obtain rfl : k = p := by simpa using hpq.symm
    have hγ : ((ConstantCompletion.mapComplexSquare (f.modulePull A)
        (ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n))
        (ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n))
        (f.modulePull (quotientRing A I n))
        (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).inv.app
          X).f k =
        (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).inv.app
          (X.X k) := by
      unfold ConstantCompletion.mapComplexSquare
      rfl
    have hpA : (f.pullAugmentation A I n N a).f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (U.quotientModule A I n)).hom =
        (f.modulePull A).map (a.f 0 ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (V.quotientModule A I n)).hom) ≫
          (f.quotientModulePullIso A I n).hom := by
      simp [Morphism.pullAugmentation, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.single_map_f_self]
    rw [CochainComplex.ι_mapBifunctorSingle₂Iso_hom_f_assoc,
      CochainComplex.ι_mapBifunctorSingle₂Iso_hom_f_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, hpA, hγ]
    rw [Functor.map_comp, Category.assoc]
    exact f.tensorQuotientIso_pull_map A I n _
  · have ha : a.f q = 0 := (HomologicalComplex.isZero_single_obj_X _ _ _ _ hq).eq_of_tgt _ _
    have hb : (f.pullAugmentation A I n N a).f q = 0 :=
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hq).eq_of_tgt _ _
    simp [ha, hb]

/-- Under the identifications of `Site.coefficientReductionIso`, the commutation of inverse
image with tensoring with `N` is the canonical comparison of derived reductions. -/
theorem Morphism.coefficientReductionIso_pull (N : CochainComplex (V.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N))
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n))
    [QuasiIso a] :
    Functor.whiskerRight (V.coefficientReductionIso A I n N hN a).hom (f.pull A) ≫
        f.finiteTensorPullComparison A I n =
      (f.coefficientReductionPullIso A N hN hN').hom ≫
        Functor.whiskerLeft (f.pull A)
          (U.coefficientReductionIso A I n _ hN' (f.pullAugmentation A I n N a)).hom := by
  apply ConstantCompletion.resolving_nat_ext (fun X : CochainComplex (V.modules A) ℤ ↦
    X.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (X.X q).IsFlat) (V.flat_kFlat_resolution A)
  intro X hX
  have hXk : X.IsKFlatIndependentCoefficients := (Site.isAcyclicTensorKFlat_iff X).1 hX.1
  have hY := ConstantCompletion.pull_flat_kFlat f.algebra f.direct f.adjunction
    (ConstantCompletion.constantMap f.algebra A) X hX.1 hX.2
  have hYk : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X) :=
    (Site.isAcyclicTensorKFlat_iff _).1 hY.1
  have : IsIso ((ConstantCompletion.extendComparison
      (ConstantCompletion.quotient V.topology A I n)).app X) :=
    (ConstantCompletion.derivedExtension _).computation X hXk
  have : IsIso ((ConstantCompletion.extendComparison
      (ConstantCompletion.quotient U.topology A I n)).app
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) :=
    (ConstantCompletion.derivedExtension _).computation _ hYk
  have hN1 : (f.pull (quotientRing A I n)).map (inv ((ConstantCompletion.extendComparison
        (ConstantCompletion.quotient V.topology A I n)).app X)) ≫
      (f.finitePullIso A I n).inv.app (DerivedCategory.Q.obj X) =
      (f.modulePull (quotientRing A I n)).mapDerivedCategoryFactors.hom.app
          (((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)
            ).mapHomologicalComplex (.up ℤ)).obj X) ≫
        DerivedCategory.Q.map ((ConstantCompletion.mapComplexSquare (f.modulePull A)
          (ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n))
          (ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n))
          (f.modulePull (quotientRing A I n))
          (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).inv.app
            X) ≫
        inv ((ConstantCompletion.extendComparison
          (ConstantCompletion.quotient U.topology A I n)).app
            (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) ≫
        (U.finiteReduction A I n).map ((f.modulePull A).mapDerivedCategoryFactors.inv.app X) := by
    have h := (f.finitePullIso_existsUnique A I n).exists.choose_spec X hX.1 hX.2
    dsimp only [pullSquareFormula] at h
    rw [Functor.map_inv, IsIso.inv_comp_eq, ← cancel_epi ((f.finitePullIso A I n).hom.app _),
      Iso.hom_inv_id_app]
    have h' := h.symm
    erw [reassoc_of% h']
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    erw [Functor.map_id, Category.id_comp, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
      Iso.hom_inv_id_app, Functor.map_id]
    rfl
  have hnat : (U.coefficientReduction A _ hN').map
        ((f.modulePull A).mapDerivedCategoryFactors.inv.app X) ≫
      (U.coefficientReductionIso A I n _ hN' (f.pullAugmentation A I n N a)).hom.app
        ((f.pull A).obj (DerivedCategory.Q.obj X)) =
      (U.coefficientReductionIso A I n _ hN' (f.pullAugmentation A I n N a)).hom.app
        (DerivedCategory.Q.obj (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) ≫
      (U.finiteRestriction A I n).map ((U.finiteReduction A I n).map
        ((f.modulePull A).mapDerivedCategoryFactors.inv.app X)) :=
    (U.coefficientReductionIso A I n _ hN' (f.pullAugmentation A I n N a)).hom.naturality _
  have hres : (f.pull A).map ((V.finiteRestriction A I n).map
        (V.extendComparisonIso A I n X hXk).inv) ≫
      (f.finiteRestrictionPullIso A I n).hom.app
        ((V.finiteReduction A I n).obj (DerivedCategory.Q.obj X)) =
      (f.finiteRestrictionPullIso A I n).hom.app (DerivedCategory.Q.obj
        (((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)
          ).mapHomologicalComplex (.up ℤ)).obj X)) ≫
      (U.finiteRestriction A I n).map ((f.pull (quotientRing A I n)).map
        (V.extendComparisonIso A I n X hXk).inv) :=
    (f.finiteRestrictionPullIso A I n).hom.naturality _
  have hN1' : (f.pull (quotientRing A I n)).map (V.extendComparisonIso A I n X hXk).inv ≫
      (f.finitePullIso A I n).inv.app (DerivedCategory.Q.obj X) =
      (f.modulePull (quotientRing A I n)).mapDerivedCategoryFactors.hom.app
          (((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)
            ).mapHomologicalComplex (.up ℤ)).obj X) ≫
        DerivedCategory.Q.map ((ConstantCompletion.mapComplexSquare (f.modulePull A)
          (ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n))
          (ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n))
          (f.modulePull (quotientRing A I n))
          (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).inv.app
            X) ≫
        (U.extendComparisonIso A I n _ hYk).inv ≫
        (U.finiteReduction A I n).map ((f.modulePull A).mapDerivedCategoryFactors.inv.app X) :=
    hN1
  have hF := f.finiteRestrictionPullIso_hom_app_Q A I n
    (((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)
      ).mapHomologicalComplex (.up ℤ)).obj X)
  have hrU : (ConstantCompletion.resFactors (ConstantCompletion.quotient U.topology A I n)).hom.app
        (((f.modulePull (quotientRing A I n)).mapHomologicalComplex (.up ℤ)).obj
          (((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)
            ).mapHomologicalComplex (.up ℤ)).obj X)) ≫
      (U.finiteRestriction A I n).map (DerivedCategory.Q.map
        ((ConstantCompletion.mapComplexSquare (f.modulePull A)
          (ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n))
          (ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n))
          (f.modulePull (quotientRing A I n))
          (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).inv.app
            X)) =
      DerivedCategory.Q.map (((ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)
        ).mapHomologicalComplex (.up ℤ)).map
        ((ConstantCompletion.mapComplexSquare (f.modulePull A)
          (ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n))
          (ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n))
          (f.modulePull (quotientRing A I n))
          (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).inv.app
            X)) ≫
      (ConstantCompletion.resFactors (ConstantCompletion.quotient U.topology A I n)).hom.app
        (((ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n)
          ).mapHomologicalComplex (.up ℤ)).obj
            (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) :=
    ((ConstantCompletion.resFactors (ConstantCompletion.quotient U.topology A I n)).hom.naturality
      _).symm
  have hB := congrArg (fun g ↦ DerivedCategory.Q.map g ≫
      (ConstantCompletion.resFactors (ConstantCompletion.quotient U.topology A I n)).hom.app
        (((ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n)
          ).mapHomologicalComplex (.up ℤ)).obj
            (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)) ≫
      (U.finiteRestriction A I n).map (U.extendComparisonIso A I n _ hYk).inv ≫
      (U.finiteRestriction A I n).map ((U.finiteReduction A I n).map
        ((f.modulePull A).mapDerivedCategoryFactors.inv.app X)))
    (f.complexReduction_pull A I n N a X)
  simp only [Functor.map_comp, Category.assoc] at hB
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Morphism.finiteTensorPullComparison, TwoSquare.hComp_app, TwoSquare.mk]
  rw [V.coefficientReductionIso_hom_app A I n N hN a X hXk, f.coefficientReductionPullIso_hom_app,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, hnat,
    U.coefficientReductionIso_hom_app A I n _ hN' _ _ hYk]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  congr 1
  rw [reassoc_of% hres, ← Functor.map_comp, hN1', Functor.map_comp, reassoc_of% hF]
  rw [Functor.map_comp, reassoc_of% hrU]
  erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
  congr 1
  rw [Functor.map_comp]
  exact hB

end CategoryTheory.AdicSites
