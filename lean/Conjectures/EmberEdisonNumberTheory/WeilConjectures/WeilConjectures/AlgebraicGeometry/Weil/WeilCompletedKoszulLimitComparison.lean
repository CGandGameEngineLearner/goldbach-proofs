/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Weil.WeilCompletedKoszulRepresentativeComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.StrictRoosDerivation
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.StrictRoosModel
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Limits.TowerTransitionEndomorphism
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RoosComplex
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedCategory.TowerLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModulesGrothendieckOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SiteCoveringAxioms
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteKInjectiveResolutionsOfUniverses
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Generator.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomotopyCategory.Products
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Triangulated.DerivedLimit
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.RGammaDerivedLimit
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleProductsExact
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleSectionsLimitsColimits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Sites.Sheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.WeaklyContractible
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleWeaklyContractibleEvaluationColimitsSupplement
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.SectionsConservative
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.WeaklyContractible
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.WContractibleAffineCover
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleDerivedCategory
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.ProEtale.WContractible
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.ProperBaseChange.IndPrincipalZariski
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ModuleSheavesColimitsForgetful
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Comparing the published Koszul fiber with the strict derived limit

This is a comparison of constructions, including the specified units. It makes no
assertion about Cech complexes, completeness, or the mapping property of completion.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A0E, 0941, 0A0A
* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Proposition 3.1.9
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

set_option backward.isDefEq.respectTransparency false in
/-- The published signed Koszul fiber computes the prescribed strict derived limit,
including the canonical degree-zero unit, after the explicit ringed-site equivalence. -/
theorem completed_fiber_strict_limit_comparison
    (X : Scheme.{u}) {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
    (r : ℕ) (a : Fin r → A)
    (C : CochainComplex (pbcModules X (pbcAdicCompletion X d)) ℤ) :
    let O := completedCechRing X d
    let F := completedCechDerivedEquiv X d
    let b := fun i ↦ completedCechScalar X d (a i)
    ∀ D : RingedKoszulLimitPresentation O r b,
      ∃ e : F.functor.obj (DerivedCategory.Q.obj (intrinsicCompletionComplex X d r a C)) ≅
          D.completion.obj (F.functor.obj (DerivedCategory.Q.obj C)),
        F.functor.map (DerivedCategory.Q.map (intrinsicCompletionComplexUnit X d r a C)) ≫
            e.hom = D.unit (F.functor.obj (DerivedCategory.Q.obj C)) := by
  classical
  dsimp only
  intro D
  let O := completedCechRing X d
  let F := completedCechDerivedEquiv X d
  let b := fun i ↦ completedCechScalar X d (a i)
  let B := ringedSiteModules.{u + 1, u + 1, u + 1, u + 1}
    ((sheafCompose (completedCechTopology X) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj O)
  let P := DerivedCategory.Q.objPreimage (F.functor.obj (DerivedCategory.Q.obj C))
  let real := DerivedCategory.Q.objObjPreimageIso (F.functor.obj (DerivedCategory.Q.obj C))
  let T := ringedKoszulTensorTowerComplex O r b P
  obtain ⟨e, he⟩ := completed_fiber_roos_comparison X d r a C P real
  have : HasExactLimitsOfShape (Discrete ℕ) (pbcModules X (pbcAdicCompletion X d)) :=
    ProEt.products_exact.{u, u + 1} X
      ((sheafCompose (ProEt.topology X) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
        (pbcAdicCompletion X d)) ℕ
  have : HasExactLimitsOfShape (Discrete ℕ) B :=
    HasExactLimitsOfShape.of_codomain_equivalence (Discrete ℕ) (completedCechModulesEquiv X d)
  obtain ⟨RF, κ, hRF, _⟩ := strictRoosDerivation.{u + 1, u + 1, u + 1, u + 2}
    (completedCechTopology X)
    ((sheafCompose (completedCechTopology X) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj O)
    (fun U x y ↦ @mul_comm (O.obj.obj U) inferInstance x y)
  let W := HomologicalComplex.quasiIso (ℕᵒᵖ ⥤ B) (.up ℤ)
  let l := Functor.isoWhiskerRight
    (completedKoszulTermwiseLimitIso (B := B)) DerivedCategory.Q
  let eta := l.hom ≫ D.comparison
  have heta : D.inverseLimit.IsRightDerivedFunctor eta W := by
    rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
    have := D.isRightDerived
    have h' := Functor.IsRightDerivedFunctor.isLeftKanExtension
      D.inverseLimit D.comparison W
    exact (Functor.isLeftKanExtension_iff_of_iso₂ eta D.comparison l
      (Iso.refl _) (by simp [eta])).mpr h'
  let rho := RF.rightDerivedUnique D.inverseLimit (roosDerivedUnit κ) eta W
  have hunit : DerivedCategory.Q.map (roosι T) ≫ κ.hom.app T ≫
      rho.hom.app (DerivedCategory.Q.obj T) = eta.app T := by
    have h := RF.rightDerivedNatTrans_app D.inverseLimit (roosDerivedUnit κ)
      eta W (𝟙 _) T
    simpa [rho, Functor.rightDerivedUnique, Functor.rightDerivedNatIso,
      roosDerivedUnit, roosInclusion, roosLimitFunctor,
      Functor.rightDerivedNatTrans, Category.assoc] using h
  let k : DerivedCategory.Q.obj (roosF.obj T) ≅
      D.completion.obj (F.functor.obj (DerivedCategory.Q.obj C)) :=
    κ.app T ≪≫ rho.app (DerivedCategory.Q.obj T) ≪≫
      D.inverseLimit.mapIso (D.tensorFactors.app P).symm ≪≫ D.completion.mapIso real
  refine ⟨e ≪≫ k, ?_⟩
  dsimp only [Iso.trans_hom]
  rw [← Category.assoc, he]
  dsimp only [k, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hunit]
  dsimp only [eta, NatTrans.comp_app, l, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  have hc : DerivedCategory.Q.map
      ((completedKoszulTermwiseLimitIso (B := B)).app T).inv ≫
      DerivedCategory.Q.map ((completedKoszulTermwiseLimitIso (B := B)).app T).hom =
        𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id]
    exact DerivedCategory.Q.map_id _
  change real.inv ≫ DerivedCategory.Q.map (ringedKoszulLimitUnit O r b P) ≫
    DerivedCategory.Q.map ((completedKoszulTermwiseLimitIso (B := B)).app T).inv ≫
    (DerivedCategory.Q.map ((completedKoszulTermwiseLimitIso (B := B)).app T).hom ≫
      D.comparison.app T) ≫
    D.inverseLimit.map (D.tensorFactors.app P).inv ≫ D.completion.map real.hom = _
  have hc' : DerivedCategory.Q.map
      ((completedKoszulTermwiseLimitIso (B := B)).app T).inv ≫
      (DerivedCategory.Q.map ((completedKoszulTermwiseLimitIso (B := B)).app T).hom ≫
        D.comparison.app T) = D.comparison.app T := by
    rw [← Category.assoc, hc, Category.id_comp]
  change _ = real.inv ≫
    (DerivedCategory.Q.map (ringedKoszulLimitUnit O r b P) ≫
      D.comparison.app T ≫ D.inverseLimit.map (D.tensorFactors.app P).inv) ≫
        D.completion.map real.hom
  simpa only [Category.assoc] using congrArg
    (fun h ↦ real.inv ≫ DerivedCategory.Q.map (ringedKoszulLimitUnit O r b P) ≫
      h ≫ D.inverseLimit.map (D.tensorFactors.app P).inv ≫ D.completion.map real.hom) hc'

end AlgebraicGeometry.Scheme
