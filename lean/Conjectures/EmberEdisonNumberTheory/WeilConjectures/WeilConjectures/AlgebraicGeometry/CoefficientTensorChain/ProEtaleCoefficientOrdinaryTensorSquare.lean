/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.CoefficientTensorTransport.ProEtaleCoefficientPullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingIsomorphismTensorTransport
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ScalarHomOrdinary.ScalarHomOrdinaryTensorComparisonSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.Monoidal
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ProEtaleCoefficients.PreservesTotalTensorKFlatQuasiIsoSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SiteCoveringAxioms
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainInverseComparison
public import Mathlib.Algebra.Category.Ring.Limits
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AlgebraicInverseImage
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdjunctionRingOperations
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricModuleConstruction
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedToposRingData
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Ringed.RingedToposMorphismSupplement
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Monoidal.Mod
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricModuleTransport
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.CochainComparisonMonoidalEquationsSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.CochainTensorCoherenceDataSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.ModuleTensorGenerators
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.CochainCoefficientArrowsSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomotopyCategory.Braided
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Monoidal.MapHomologicalComplex
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.PreservesFlat
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Ringed.RingedDerivedTensorNativeSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.BraidedLocalizationSquare
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.OplaxOfLaxSquare
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Ring.ProEtaleRingSheafChangeAdjunctionSupplement
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ScalarHomOrdinary.ScalarHomOrdinaryTensorComparisonSupplement

/-! # The ordinary coefficient restriction tensor square

## References

* Stacks Project, Modules on Sites, Tag 03EL
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] CategoryTheory.Functor.map₂HomologicalComplex
  AlgebraicGeometry.Scheme.proEtaleRingModuleDirectImage
  SheafOfModules.pushforward SheafOfModules.restrictScalars
  PresheafOfModules.pushforward PresheafOfModules.restrictScalars
  PresheafOfModules.pushforward₀ PresheafOfModules.pushforward₀Obj
  PresheafOfModules.restrictScalarsObj
attribute [local irreducible] SheafOfModules.monoidalCategory
universe u
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.CoefficientTensorChain

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (R : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
  (S : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
  (c : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R ≅ S)

private theorem tensor_pair_map {M M' N N' : proEtaleRingModules Y R}
    (v : M ⟶ M') (w : N ⟶ N') (V : Y.ProEtᵒᵖ)
    (m : M.val.obj V) (n : N.val.obj V) :
    ((SheafOfModules.monoidalCategory R).tensorHom v w).val.app V
        (proEtaleTensorPair Y R M N V m n) =
      proEtaleTensorPair Y R M' N' V (v.val.app V m) (w.val.app V n) := by
  exact SheafOfModules.ScalarHomOrdinary.pure_map R v w V m n

private theorem ordinaryPullback_inv_unit (M : proEtaleRingModules Y R)
    (V : Y.ProEtᵒᵖ) (m : M.val.obj V) :
    ((ordinaryPullback f R S c).inv.app M).val.app
        ((proEtaleBaseChange f).op.obj V)
        (((proEtaleRingModuleAdjunction f R
          ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
          (Iso.refl _)).unit.app M).val.app V m) =
      ((proEtaleRingModuleAdjunction f R S c).unit.app M).val.app
        V m := by
  have hm := unit_mateEquiv
    (proEtaleRingModuleAdjunction f R S c)
    (proEtaleRingModuleAdjunction f R
      ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R) (Iso.refl _))
    (TwoSquare.mk _ _ _ _ (proEtaleRingRestrictionPullbackInv f R R
      ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R) S
      (𝟙 R) c.hom (Iso.refl _) c (by simp))) M
  have hmate := restrictionPullback_mate f R R
    ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R) S
    (𝟙 R) c.hom (Iso.refl _) c (by simp)
  rw [hmate] at hm
  have h := congrArg (fun v ↦ v.val.app V m) hm
  have hd := (Classical.choose_spec
    (proEtaleRingRestrictionDirectImage_existsUnique f R R
      ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R) S
      (𝟙 R) c.hom (Iso.refl _) c (by simp))).1
    ((proEtaleRingModulePullback f R S c).obj M) V
    (((proEtaleRingModuleAdjunction f R S c).unit.app M).val.app V m)
  dsimp only [ordinaryPullback, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    isoWhiskerRight_inv, whiskerRight_app, leftUnitor_inv_app, Iso.refl_inv, NatTrans.id_app]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, asIso_hom]
  exact h.symm.trans hd

private theorem ordinary_tensor_pure (M N : proEtaleRingModules Y R)
    (V : Y.ProEtᵒᵖ) (m : M.val.obj V) (n : N.val.obj V) :
    (proEtaleOrdinaryTensorPullback f R S c M N).hom.val.app
        ((proEtaleBaseChange f).op.obj V)
        (((proEtaleRingModuleAdjunction f R S c).unit.app
          (((proEtaleOrdinaryTensor Y R).obj M).obj N)).val.app V
            (proEtaleTensorPair Y R M N V m n)) =
      proEtaleTensorPair X S ((proEtaleRingModulePullback f R S c).obj M)
        ((proEtaleRingModulePullback f R S c).obj N) ((proEtaleBaseChange f).op.obj V)
        (((proEtaleRingModuleAdjunction f R S c).unit.app M).val.app V m)
        (((proEtaleRingModuleAdjunction f R S c).unit.app N).val.app V n) := by
  exact (Classical.choose_spec
    (proEtaleOrdinaryTensorPullback_existsUnique f R S c).exists).2 M N V.unop m n

attribute [local irreducible] ordinaryPullback proEtaleOrdinaryTensorPullback
  proEtaleRingModulePullback

private theorem ordinary_inverse_square
    (o : SheafOfModules.RingIsoTensorTransport
      (J := ProEt.topology X)
      (R := (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R) (S := S) c)
    (M N : proEtaleRingModules Y R) :
    (ordinaryPullback f R S c).inv.app
        (((proEtaleOrdinaryTensor Y R).obj M).obj N) ≫
        (pbcRestrict c.hom).map (proEtaleOrdinaryTensorPullback f R S c M N).hom ≫
        o.monoidal.toMonoidal.toOplaxMonoidal.δ
          ((proEtaleRingModulePullback f R S c).obj M)
          ((proEtaleRingModulePullback f R S c).obj N) =
      (proEtaleOrdinaryTensorPullback f R
        ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
        (Iso.refl _) M N).hom ≫
        (SheafOfModules.monoidalCategory
          ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)).tensorHom
          ((ordinaryPullback f R S c).inv.app M)
          ((ordinaryPullback f R S c).inv.app N) := by
  apply ((proEtaleRingModuleAdjunction f R
    ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
    (Iso.refl _)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply SheafOfModules.ScalarHomOrdinary.pure_hom_ext R M N _
  intro V m n
  have hc := ordinary_tensor_pure f R S c M N V m n
  have hi := ordinary_tensor_pure f R
    ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
    (Iso.refl _) M N V m n
  change (o.monoidal.toMonoidal.toOplaxMonoidal.δ _ _).val.app _
      ((proEtaleOrdinaryTensorPullback f R S c M N).hom.val.app _
        (((ordinaryPullback f R S c).inv.app _).val.app _
          (((proEtaleRingModuleAdjunction f R
            ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
            (Iso.refl _)).unit.app _).val.app V
            (proEtaleTensorPair Y R M N V m n)))) =
    ((SheafOfModules.monoidalCategory
      ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)).tensorHom
        ((ordinaryPullback f R S c).inv.app M)
        ((ordinaryPullback f R S c).inv.app N)).val.app _
      ((proEtaleOrdinaryTensorPullback f R
        ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
        (Iso.refl _) M N).hom.val.app _
          (((proEtaleRingModuleAdjunction f R
            ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
            (Iso.refl _)).unit.app _).val.app V
            (proEtaleTensorPair Y R M N V m n)))
  erw [ordinaryPullback_inv_unit f R S c, hc, hi]
  rw [tensor_pair_map,
    ordinaryPullback_inv_unit f R S c, ordinaryPullback_inv_unit f R S c]
  exact o.pure_hom _ _ _ _ _

private theorem invert_square {A : Type*} [Category* A]
    {a b d e z : A} (mu : a ≅ b) (beta : a ≅ d) (nu : d ≅ e)
    (pair : z ≅ e) (delta : b ⟶ z)
    (h : beta.inv ≫ mu.hom ≫ delta = nu.hom ≫ pair.inv) :
    mu.inv ≫ beta.hom = delta ≫ pair.hom ≫ nu.inv := by
  apply (cancel_epi mu.hom).1
  apply (cancel_epi beta.inv).1
  have hh := congrArg (fun v ↦ v ≫ pair.hom ≫ nu.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id] using hh.symm

/-- Coefficient restriction commutes with the canonical ordinary tensor pullback. -/
theorem ordinary_square
    (o : SheafOfModules.RingIsoTensorTransport
      (J := ProEt.topology X)
      (R := (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R) (S := S) c)
    (M N : proEtaleRingModules Y R) :
    (pbcRestrict c.hom).map (proEtaleOrdinaryTensorPullback f R S c M N).inv ≫
        (ordinaryPullback f R S c).hom.app
          (((proEtaleOrdinaryTensor Y R).obj M).obj N) =
      o.monoidal.toMonoidal.toOplaxMonoidal.δ
          ((proEtaleRingModulePullback f R S c).obj M)
          ((proEtaleRingModulePullback f R S c).obj N) ≫
        (SheafOfModules.monoidalCategory
          ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)).tensorHom
          ((ordinaryPullback f R S c).hom.app M)
          ((ordinaryPullback f R S c).hom.app N) ≫
        (proEtaleOrdinaryTensorPullback f R
          ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
          (Iso.refl _) M N).inv := by
  let := SheafOfModules.monoidalCategory
    ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
  exact invert_square
    ((pbcRestrict c.hom).mapIso (proEtaleOrdinaryTensorPullback f R S c M N))
    ((ordinaryPullback f R S c).app _)
    (proEtaleOrdinaryTensorPullback f R
      ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R) (Iso.refl _) M N)
    (MonoidalCategory.tensorIso ((ordinaryPullback f R S c).app M)
      ((ordinaryPullback f R S c).app N)) _
    (ordinary_inverse_square f R S c o M N)

private theorem complex_component (P : CochainComplex (proEtaleRingModules Y R) ℤ)
    (n : ℤ) :
    ((complexPullback f R S c).hom.app P).f n =
      (ordinaryPullback f R S c).hom.app (P.X n) := by
  simp only [complexPullback, Functor.mapHomologicalComplexCompIso_hom_app_f]

private theorem ordinary_bifunctor_square
    (o : SheafOfModules.RingIsoTensorTransport
      (J := ProEt.topology X)
      (R := (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R) (S := S) c)
    (M N : proEtaleRingModules Y R) :
    (pbcRestrict c.hom).map (proEtaleOrdinaryTensorPullback f R S c M N).inv ≫
        (ordinaryPullback f R S c).hom.app
          (((proEtaleOrdinaryTensor Y R).obj M).obj N) =
      o.monoidal.toMonoidal.toOplaxMonoidal.δ
          ((proEtaleRingModulePullback f R S c).obj M)
          ((proEtaleRingModulePullback f R S c).obj N) ≫
        ((proEtaleOrdinaryTensor X
          ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)).map
            ((ordinaryPullback f R S c).hom.app M)).app
              ((pbcRestrict c.hom).obj ((proEtaleRingModulePullback f R S c).obj N)) ≫
        ((proEtaleOrdinaryTensor X
          ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)).obj
            ((proEtaleRingModulePullback f R
              ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
              (Iso.refl _)).obj M)).map ((ordinaryPullback f R S c).hom.app N) ≫
        (proEtaleOrdinaryTensorPullback f R
          ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R)
          (Iso.refl _) M N).inv := by
  simpa only [proEtaleOrdinaryTensor, MonoidalCategory.curriedTensor_map_app,
    MonoidalCategory.curriedTensor_obj_map, MonoidalCategory.tensorHom_def,
    Category.assoc] using ordinary_square f R S c o M N

end AlgebraicGeometry.Scheme.CoefficientTensorChain
