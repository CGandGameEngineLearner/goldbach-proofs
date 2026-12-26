/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleToposFunctorialityInverseImage
public import Mathlib.CategoryTheory.Sites.Pullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SiteCoveringAxioms
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.HasLeftKanExtension
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.HasSheafify
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Sites.Proetale
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SitePullbackAbelianUnderlying
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleInverseImage
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleDerivedCategory
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.LiftsGroupRingObjects
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.LiftedCommRingBranch
public import Mathlib.AlgebraicGeometry.Scheme
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Right.RightDerivedFunctorOfQuasiIsoResolutions
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.PreservesQuasiIso
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ModuleSheavesColimitsForgetful
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Bounded.ProEtaleBoundedContinuitySections
public import Mathlib.Algebra.Homology.Functor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Comp

/-!
# The presheaf description of bounded-below higher direct images

All coefficient sheaves, complexes, presheaves and conclusions use the original
small pro-etale sites. The AsSmall model is used only to construct resolutions.

## References

* Stacks Project, Tags 0D6I, 03D1, 079P
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.ProEt

/-- Sectionwise additivity of transport back to the original site. -/
instance ringModuleFromModel_additive {X : Scheme.{u}}
    (R : Sheaf (topology X) RingCat.{u + 1}) :
    (proEtaleModuleFromModel R).Additive := ⟨by intros; rfl⟩

/-- The sectionwise identity identifies round-trip transport with the original modules. -/
noncomputable def ringModuleModelRoundTrip {X : Scheme.{u}}
    (R : Sheaf (topology X) RingCat.{u + 1}) :
    𝟭 (ringedSiteModules.{u + 1} R) ≅
      proEtaleModuleToModel R ⋙ proEtaleModuleFromModel R :=
  NatIso.ofComponents (fun M ↦ (SheafOfModules.fullyFaithfulForget R).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ Iso.refl _)))

/-- The model replacement used by ring hypercohomology, before transport back. -/
noncomputable def ringModuleModelResolutionFunctor {X : Scheme.{u}}
    (R : Sheaf (topology X) RingCat.{u + 1}) :=
  let S := ((AsSmall.down : proEtaleSiteModel X ⥤ X.ProEt).sheafPushforwardContinuous
    RingCat.{u + 1} (proEtaleModelTopology X) (topology X)).obj R
  letI := SheafOfModules.isGrothendieckAbelian S
  (proEtaleModuleToModel R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    CochainComplex.kInjectiveResolutionFunctor.{u + 1} (ringedSiteModules.{u + 1} S)

/-- One functorial resolution on the original site, transported from the small model. -/
noncomputable def ringModuleResolutionFunctor {X : Scheme.{u}}
    (R : Sheaf (topology X) RingCat.{u + 1}) :
    CochainComplex (ringedSiteModules.{u + 1} R) ℤ ⥤
      CochainComplex (ringedSiteModules.{u + 1} R) ℤ :=
  ringModuleModelResolutionFunctor R ⋙
    (proEtaleModuleFromModel R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The actual augmentation of the transported functorial resolution. -/
noncomputable def ringModuleResolutionMap {X : Scheme.{u}}
    (R : Sheaf (topology X) RingCat.{u + 1})
    (K : CochainComplex (ringedSiteModules.{u + 1} R) ℤ) :
    K ⟶ (ringModuleResolutionFunctor R).obj K :=
  let S := ((AsSmall.down : proEtaleSiteModel X ⥤ X.ProEt).sheafPushforwardContinuous
    RingCat.{u + 1} (proEtaleModelTopology X) (topology X)).obj R
  letI := SheafOfModules.isGrothendieckAbelian S
  let A := (proEtaleModuleToModel R).mapHomologicalComplex (ComplexShape.up ℤ)
  let B := (proEtaleModuleFromModel R).mapHomologicalComplex (ComplexShape.up ℤ)
  let s : A.obj K ⟶ (CochainComplex.kInjectiveResolutionFunctor.{u + 1}
      (ringedSiteModules.{u + 1} S)).obj (A.obj K) :=
    (CochainComplex.toKInjectiveResolution.{u + 1} (ringedSiteModules.{u + 1} S)).app
      (A.obj K)
  ((Functor.mapHomologicalComplexIdIso (ringedSiteModules.{u + 1} R)
      (ComplexShape.up ℤ)).symm ≪≫
    NatIso.mapHomologicalComplex (ringModuleModelRoundTrip R) (ComplexShape.up ℤ)).hom.app K ≫
    B.map s

/-- The specified transported complex and augmentation form a K-injective resolution. -/
theorem ringModuleResolution_isKInjective_quasiIso {X : Scheme.{u}}
    (R : Sheaf (topology X) RingCat.{u + 1})
    (K : CochainComplex (ringedSiteModules.{u + 1} R) ℤ) :
    ((ringModuleResolutionFunctor R).obj K).IsKInjective ∧
      QuasiIso (ringModuleResolutionMap R K) := by
  let S := ((AsSmall.down : proEtaleSiteModel X ⥤ X.ProEt).sheafPushforwardContinuous
    RingCat.{u + 1} (proEtaleModelTopology X) (topology X)).obj R
  let := SheafOfModules.isGrothendieckAbelian S
  let : (AsSmall.equiv.{u, u + 1, u + 1} (C := X.ProEt)).functor.IsContinuous
      (topology X) (proEtaleModelTopology X) := proEtaleModelUp_isContinuous X
  let : (AsSmall.equiv.{u, u + 1, u + 1} (C := X.ProEt)).inverse.IsContinuous
      (proEtaleModelTopology X) (topology X) := by
    change AsSmall.down.IsContinuous (proEtaleModelTopology X) (topology X)
    infer_instance
  let e : SheafOfModules.{u + 1} S ≌ SheafOfModules.{u + 1} R :=
    SheafOfModules.pushforwardPushforwardEquivalence
      (AsSmall.equiv.{u, u + 1, u + 1} (C := X.ProEt)) (𝟙 R) (𝟙 S)
      (by ext U; dsimp [AsSmall.equiv]; erw [S.obj.map_id]; rfl)
      (by ext U; dsimp [AsSmall.equiv]; erw [R.obj.map_id]; rfl)
  let : (proEtaleModuleFromModel R).IsEquivalence :=
    inferInstanceAs e.functor.IsEquivalence
  constructor
  · change CochainComplex.IsKInjective
      (((proEtaleModuleFromModel R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.kInjectiveResolutionFunctor.{u + 1}
          (ringedSiteModules.{u + 1} S)).obj
            (((proEtaleModuleToModel R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
    infer_instance
  · let A := (proEtaleModuleToModel R).mapHomologicalComplex (ComplexShape.up ℤ)
    let B := (proEtaleModuleFromModel R).mapHomologicalComplex (ComplexShape.up ℤ)
    let s := (CochainComplex.toKInjectiveResolution.{u + 1}
      (ringedSiteModules.{u + 1} S)).app (A.obj K)
    have : QuasiIso s := (CochainComplex.monoQuasiIso_toKInjectiveResolution_app.{u + 1}
      (ringedSiteModules.{u + 1} S) (A.obj K)).2
    have : QuasiIso (B.map s) := inferInstance
    change QuasiIso (_ ≫ B.map s)
    exact quasiIso_comp _ (B.map s)

/-- Evaluation on the model, forgetting only the sectionwise module action. -/
noncomputable def ringModuleModelEvaluation {X : Scheme.{u}}
    (R : Sheaf (topology X) RingCat.{u + 1}) (U : X.ProEt) :=
  let S := ((AsSmall.down : proEtaleSiteModel X ⥤ X.ProEt).sheafPushforwardContinuous
    RingCat.{u + 1} (proEtaleModelTopology X) (topology X)).obj R
  SheafOfModules.evaluation S (op (AsSmall.up.obj U)) ⋙
    forget₂ (ModuleCat.{u + 1} (S.obj.obj (op (AsSmall.up.obj U)))) AddCommGrpCat.{u + 1}

/-- Sectionwise evaluation is additive. -/
instance ringModuleModelEvaluation_additive {X : Scheme.{u}}
    (R : Sheaf (topology X) RingCat.{u + 1}) (U : X.ProEt) :
    (ringModuleModelEvaluation R U).Additive := ⟨by intros; rfl⟩

end AlgebraicGeometry.Scheme.ProEt
