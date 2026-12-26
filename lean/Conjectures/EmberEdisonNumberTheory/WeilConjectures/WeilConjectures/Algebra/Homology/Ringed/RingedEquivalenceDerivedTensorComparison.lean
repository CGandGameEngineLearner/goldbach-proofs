/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SiteDerivedTensorDescentIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Whiskering
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Localization.Prod
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorHomotopy
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorMappingCone
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.Monoidal
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedKFlatSingleTensorComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SiteDerivedTensorDescentIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Whiskering
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.RingTheory.Flat.CategoryTheory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.Algebra.Homology.BifunctorFlip
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorHomotopy
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorMappingCone
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Localization.CalculusOfFractions
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatFixedTensor.KFlatFixedTensorTriangulatedSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatTensorPreservesQuasiIsoIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Principal.PrincipalKoszulQuotientTowersSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.Bifunctor

/-! # Derived tensor comparison for an exact tensor equivalence

## References

* Stacks Project, Tags 06YN, 06YS and 06YU
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

universe c h d k r w w'
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace SheafOfModules

private theorem ringedEquivalence_kFlat_image
    {C : Type c} [Category.{h} C] [EssentiallySmall.{r} C]
    {D : Type d} [Category.{k} D] [EssentiallySmall.{r} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{r}) (S : Sheaf K CommRingCat.{r})
    [HasDerivedCategory.{w} (ringedSiteModules.{r}
      ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R))]
    [HasDerivedCategory.{w'} (ringedSiteModules.{r}
      ((sheafCompose K (forget₂ CommRingCat.{r} RingCat.{r})).obj S))]
    (F : ringedSiteModules.{r}
        ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R) ⥤
      ringedSiteModules.{r}
        ((sheafCompose K (forget₂ CommRingCat.{r} RingCat.{r})).obj S))
    [F.Additive] [F.IsEquivalence]
    (c₀ : tensor _ ⋙ F ≅ F.prod F ⋙ tensor _)
    (P : CochainComplex (KFlatFixedTensor.Modules R) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients (R := R) P) :
    CochainComplex.IsKFlatIndependentCoefficients (R := S)
      ((F.mapHomologicalComplex (.up ℤ)).obj P) := by
  classical
  let : ∀ (I₁ I₂ : Type r), HasColimitsOfShape (Discrete I₂)
      (PresheafOfModules.{r}
        ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R).obj) :=
    fun _ _ ↦ PresheafOfModules.hasColimitsOfShape _ _
  let : ∀ (I₁ I₂ : Type r), HasColimitsOfShape (Discrete I₂)
      (PresheafOfModules.{r}
        ((sheafCompose K (forget₂ CommRingCat.{r} RingCat.{r})).obj S).obj) :=
    fun _ _ ↦ PresheafOfModules.hasColimitsOfShape _ _
  let := isMonoidal_W_independentCoefficients R
  let := isMonoidal_W_independentCoefficients S
  let := monoidalCategory R
  let := monoidalCategory S
  let := symmetricCategory R
  let := symmetricCategory S
  let := cochainModulesPreadditive R
  let := cochainModulesPreadditive S
  let A := KFlatFixedTensor.Modules R
  let B := KFlatFixedTensor.Modules S
  let : HasCoproducts.{0} A := fun I ↦ by
    let : HasColimitsOfShape (Discrete I) (PresheafOfModules.{r}
        ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R).obj) :=
      PresheafOfModules.hasColimitsOfShape _ _
    exact
      SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _
  let : HasCoproducts.{0} B := fun I ↦ by
    let : HasColimitsOfShape (Discrete I) (PresheafOfModules.{r}
        ((sheafCompose K (forget₂ CommRingCat.{r} RingCat.{r})).obj S).obj) :=
      PresheafOfModules.hasColimitsOfShape _ _
    exact
      SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _
  let : HasFiniteCoproducts A := hasFiniteCoproducts_of_hasCoproducts (C := A)
  let : HasFiniteCoproducts B := hasFiniteCoproducts_of_hasCoproducts (C := B)
  let FC := F.mapHomologicalComplex (.up ℤ)
  let τ : (Functor.postcompose₂.obj F).obj (curriedTensor A) ≅
      (((Functor.whiskeringLeft₂ B).obj F).obj F).obj (curriedTensor B) :=
    NatIso.ofComponents (fun M ↦ NatIso.ofComponents (fun N ↦ c₀.app (M, N)) (by
      intro N N' g
      change F.map (M ◁ g) ≫ _ = _ ≫ (F.obj M ◁ F.map g)
      have h := c₀.hom.naturality (Prod.mkHom (𝟙 M) g)
      change F.map (𝟙 M ⊗ₘ g) ≫ _ = _ ≫ (F.map (𝟙 M) ⊗ₘ F.map g) at h
      rw [id_tensorHom, F.map_id, id_tensorHom] at h
      exact h)) (by
      intro M M' g
      apply NatTrans.ext
      funext N
      change F.map (g ▷ N) ≫ _ = _ ≫ (F.map g ▷ F.obj N)
      have h := c₀.hom.naturality (Prod.mkHom g (𝟙 N))
      change F.map (g ⊗ₘ 𝟙 N) ≫ _ = _ ≫ (F.map g ⊗ₘ F.map (𝟙 N)) at h
      rw [tensorHom_id, F.map_id, tensorHom_id] at h
      exact h)
  let tC (P Q : CochainComplex A ℤ) :=
    asIso (HomologicalComplex.mapBifunctorComparison τ.hom (.up ℤ) P Q)
  intro Z hZ
  let e := F.asEquivalence.mapHomologicalComplex (.up ℤ)
  have hZ' : (e.inverse.obj Z).Acyclic := by
    intro q
    exact (hZ q).map F.asEquivalence.inverse
  have ht := hP (e.inverse.obj Z) hZ'
  have ht' : (FC.obj (CochainComplex.mapBifunctor
      (e.inverse.obj Z) P (curriedTensor A))).Acyclic := by
    intro q
    exact (ht q).map F
  have ht'' : (CochainComplex.mapBifunctor (FC.obj (e.inverse.obj Z))
      (FC.obj P) (curriedTensor B)).Acyclic := by
    intro q
    exact (ht' q).of_iso (tC (e.inverse.obj Z) P)
  let j := (Functor.uncurry.obj (curriedTensor B).map₂CochainComplex).mapIso
    (Iso.prod (e.counitIso.app Z) (Iso.refl (FC.obj P)))
  intro q
  exact (ht'' q).of_iso j

/-- An additive equivalence preserving ordinary sheaf tensor preserves derived tensor
against a module in degree zero. No Tor bound, scalar reduction or slice site is assumed. -/
theorem ringedEquivalence_derivedTensorComparison
    {C : Type c} [Category.{h} C] [EssentiallySmall.{r} C]
    {D : Type d} [Category.{k} D] [EssentiallySmall.{r} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{r}) (S : Sheaf K CommRingCat.{r})
    [HasDerivedCategory.{w} (ringedSiteModules.{r}
      ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R))]
    [HasDerivedCategory.{w'} (ringedSiteModules.{r}
      ((sheafCompose K (forget₂ CommRingCat.{r} RingCat.{r})).obj S))]
    (F : ringedSiteModules.{r}
        ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R) ⥤
      ringedSiteModules.{r}
        ((sheafCompose K (forget₂ CommRingCat.{r} RingCat.{r})).obj S))
    [F.Additive] [F.IsEquivalence]
    (c₀ : tensor _ ⋙ F ≅ F.prod F ⋙ tensor _) :
    ∀ (X : DerivedCategory (ringedSiteModules.{r}
        ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R)))
      (N : ringedSiteModules.{r}
        ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R)),
      Nonempty (F.mapDerivedCategory.obj
          ((siteDerivedTensorIndependentCoefficients J R).obj
            (X, (DerivedCategory.singleFunctor _ 0).obj N)) ≅
        (siteDerivedTensorIndependentCoefficients K S).obj
          (F.mapDerivedCategory.obj X, (DerivedCategory.singleFunctor _ 0).obj (F.obj N))) := by
  classical
  let := isMonoidal_W_independentCoefficients R
  let := isMonoidal_W_independentCoefficients S
  let := monoidalCategory R
  let := monoidalCategory S
  let := cochainModulesPreadditive R
  let := cochainModulesPreadditive S
  let FC := F.mapHomologicalComplex (.up ℤ)
  intro X N
  let Y := DerivedCategory.Q.objPreimage X
  obtain ⟨P, p, hP, _, hp, _⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients (R := R) Y
  let := hp
  let eP := asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X
  obtain ⟨cR, _⟩ := (ringed_kFlat_single_tensor_comparison R).exists
  obtain ⟨cS, _⟩ := (ringed_kFlat_single_tensor_comparison S).exists
  let sR : (siteDerivedTensorIndependentCoefficients J R).obj
      (DerivedCategory.Q.obj P, (DerivedCategory.singleFunctor _ 0).obj N) ≅
      DerivedCategory.Q.obj (((tensorRight N).mapHomologicalComplex (.up ℤ)).obj P) :=
    (siteDerivedTensorIndependentCoefficients J R).mapIso
      (Iso.prod (Iso.refl _) ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N)) ≪≫
        cR P hP N
  let sS : (siteDerivedTensorIndependentCoefficients K S).obj
      (DerivedCategory.Q.obj (FC.obj P),
        (DerivedCategory.singleFunctor _ 0).obj (F.obj N)) ≅
      DerivedCategory.Q.obj
        (((tensorRight (F.obj N)).mapHomologicalComplex (.up ℤ)).obj (FC.obj P)) :=
    (siteDerivedTensorIndependentCoefficients K S).mapIso
      (Iso.prod (Iso.refl _) ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (F.obj N))) ≪≫
        cS (FC.obj P) (ringedEquivalence_kFlat_image R S F c₀ P hP) (F.obj N)
  let tN : FC.obj (((tensorRight N).mapHomologicalComplex (.up ℤ)).obj P) ≅
      ((tensorRight (F.obj N)).mapHomologicalComplex (.up ℤ)).obj (FC.obj P) :=
    HomologicalComplex.Hom.isoOfComponents (fun q ↦ c₀.app (P.X q, N)) (by
      intro i j hij
      change (c₀.app (P.X i, N)).hom ≫ (F.map (P.d i j) ▷ F.obj N) =
        F.map (P.d i j ▷ N) ≫ (c₀.app (P.X j, N)).hom
      have h := c₀.hom.naturality (Prod.mkHom (P.d i j) (𝟙 N))
      change F.map (P.d i j ⊗ₘ 𝟙 N) ≫ _ = _ ≫
        (F.map (P.d i j) ⊗ₘ F.map (𝟙 N)) at h
      rw [tensorHom_id, F.map_id, tensorHom_id] at h
      exact h.symm)
  exact ⟨F.mapDerivedCategory.mapIso
      ((siteDerivedTensorIndependentCoefficients J R).mapIso
        (Iso.prod eP.symm (Iso.refl _))) ≪≫ F.mapDerivedCategory.mapIso sR ≪≫
    F.mapDerivedCategoryFactors.app _ ≪≫ DerivedCategory.Q.mapIso tN ≪≫ sS.symm ≪≫
      (siteDerivedTensorIndependentCoefficients K S).mapIso
        (Iso.prod ((F.mapDerivedCategoryFactors.app P).symm ≪≫
          F.mapDerivedCategory.mapIso eP) (Iso.refl _))⟩

end SheafOfModules
