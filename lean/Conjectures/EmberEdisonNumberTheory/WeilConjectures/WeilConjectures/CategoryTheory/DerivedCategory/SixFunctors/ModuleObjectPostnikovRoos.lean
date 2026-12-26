/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.CondensedModuleDerivedPushpull
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SixFunctors.ModuleObjects
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Triangulated.HomotopyLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.SixFunctors.RoosEventuallyConstant
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.InternalAbelianSheafModuleEquivalence
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Monoidal.Internal.FunctorCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingObjects.Ab
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.MonObj
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ModuleObjects.MapMod
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleProductsExact
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleSectionsLimitsColimits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Sites.Sheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.WeaklyContractible
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleWeaklyContractibleEvaluationColimitsSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModulesGrothendieckOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SiteCoveringAxioms
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteKInjectiveResolutionsOfUniverses
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Generator.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomotopyCategory.Products
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Triangulated.DerivedLimit
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.RGammaDerivedLimit
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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

/-! The canonical Postnikov Roos cone for condensed module objects. -/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

namespace DerivedCategory

/-- The inverse tower of canonical lower truncations, with the canonical transition maps. -/
def lowerPostnikovTower {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (K : DerivedCategory C) : ℕᵒᵖ ⥤ DerivedCategory C :=
  Functor.ofOpSequence (X := fun n : ℕ ↦ (TStructure.t.truncGE (-(n : ℤ))).obj K)
    (fun n ↦ (TStructure.t.natTransTruncGEOfLE (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))
      (by omega)).app K)

/-- The canonical quotient cone over the lower Postnikov tower. -/
def lowerPostnikovCone {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (K : DerivedCategory C) : Cone (lowerPostnikovTower K) :=
  Cone.mk K (NatTrans.ofOpSequence
    (fun n ↦ (TStructure.t.truncGEπ (-(n : ℤ))).app K) (fun n ↦ by
      simp [lowerPostnikovTower]))

end DerivedCategory

private theorem lower_postnikov_isHomotopyLimit
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [HasCountableProducts (DerivedCategory C)]
    (hprod : ∀ j : ℤ, PreservesLimitsOfShape (Discrete ℕ)
      (DerivedCategory.homologyFunctor C j)) (K : DerivedCategory C) :
    IsHomotopyLimit (DerivedCategory.lowerPostnikovCone K) := by
  let F := DerivedCategory.lowerPostnikovTower K
  let c := DerivedCategory.lowerPostnikovCone K
  let P : Fan (fun n : ℕ ↦ F.obj (op n)) := Fan.mk _ (Pi.π _)
  let hP : IsLimit P := productIsProduct _
  let ℓ : K ⟶ P.pt := Fan.IsLimit.lift hP (fun n ↦ c.π.app (op n))
  obtain ⟨L, a, δ, hT⟩ := distinguished_cocone_triangle₁ (𝟙 P.pt - towerShift hP)
  let T := Triangle.mk a (𝟙 P.pt - towerShift hP) δ
  have hz : ℓ ≫ (𝟙 P.pt - towerShift hP) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, lift_comp_towerShift hP c]
    exact sub_self _
  obtain ⟨v, hv⟩ := T.coyoneda_exact₂ hT ℓ hz
  change K ⟶ L at v
  change ℓ = v ≫ a at hv
  have ha : a ≫ towerShift hP = a := by
    have hh := comp_distTriang_mor_zero₁₂ T hT
    change a ≫ (𝟙 P.pt - towerShift hP) = 0 at hh
    exact (sub_eq_zero.mp (by
      simpa only [Preadditive.comp_sub, Category.comp_id] using hh)).symm
  let cL : Cone F := Cone.mk L (NatTrans.ofOpSequence
    (fun n ↦ a ≫ P.proj n) (fun n ↦ by
      change 𝟙 L ≫ a ≫ P.proj n =
        (a ≫ P.proj (n + 1)) ≫ F.map (homOfLE n.le_succ).op
      rw [Category.id_comp]
      symm
      rw [Category.assoc, ← towerShift_proj, ← Category.assoc, ha]))
  have hfac : ∀ n : ℕ, v ≫ cL.π.app (op n) = c.π.app (op n) := by
    intro n
    dsimp [cL]
    rw [← Category.assoc, ← hv]
    exact Fan.IsLimit.fac hP _ n
  have hcL : IsHomotopyLimit cL := by
    refine ⟨P, hP, δ, ?_⟩
    have hh : Fan.IsLimit.lift hP (fun n ↦ cL.π.app (op n)) = a := by
      apply Fan.IsLimit.hom_ext hP
      intro n
      exact Fan.IsLimit.fac hP _ n
    simpa only [hh] using hT
  have hvIso : IsIso v := by
    apply DerivedCategory.isIso_iff C v |>.2
    intro q
    let N : ℕ := (1 - q).toNat
    have hπ (n : ℕ) (hn : N ≤ n) (r : ℤ) (hr : q - 1 ≤ r) :
        IsIso ((DerivedCategory.homologyFunctor C r).map (c.π.app (op n))) := by
      exact DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app K (-(n : ℤ)) r
        (by dsimp [N] at hn; omega)
    have ht (n : ℕ) (hn : N ≤ n) (r : ℤ) (hr : q - 1 ≤ r) :
        IsIso ((DerivedCategory.homologyFunctor C r).map
          (F.map (homOfLE n.le_succ).op)) := by
      have := hπ n hn r hr
      have := hπ (n + 1) (by omega) r hr
      have hh := congrArg (DerivedCategory.homologyFunctor C r).map
        (c.w (homOfLE n.le_succ).op)
      simp only [Functor.map_comp] at hh
      have hcomp : IsIso (((DerivedCategory.homologyFunctor C r).map
          (c.π.app (op (n + 1)))) ≫
          (DerivedCategory.homologyFunctor C r).map
            (F.map (homOfLE n.le_succ).op)) := by
        rw [hh]
        infer_instance
      exact IsIso.of_isIso_comp_left
        ((DerivedCategory.homologyFunctor C r).map (c.π.app (op (n + 1))))
        ((DerivedCategory.homologyFunctor C r).map (F.map (homOfLE n.le_succ).op))
    have hi := DerivedCategory.isIso_homology_map_cone_leg_of_eventually_isIso
      F cL hcL hprod q N (fun n hn ↦ ⟨ht n hn q (by omega), ht n hn (q - 1) le_rfl⟩)
      N le_rfl
    have := hπ N le_rfl q (by omega)
    have hh := congrArg (DerivedCategory.homologyFunctor C q).map (hfac N)
    rw [Functor.map_comp] at hh
    have hcomp : IsIso (((DerivedCategory.homologyFunctor C q).map v) ≫
        (DerivedCategory.homologyFunctor C q).map (cL.π.app (op N))) := by
      rw [hh]
      infer_instance
    exact IsIso.of_isIso_comp_right
      ((DerivedCategory.homologyFunctor C q).map v)
      ((DerivedCategory.homologyFunctor C q).map (cL.π.app (op N)))
  apply hcL.of_iso (Iso.refl F) c (asIso v).symm
  intro n
  simp only [Iso.refl_hom, NatTrans.id_app, Category.comp_id, Iso.symm_hom, asIso_inv]
  rw [← hfac n, IsIso.inv_hom_id_assoc]

private theorem exact_products (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : AlgebraicGeometry.Scheme.{u}) :
    HasExactLimitsOfShape (Discrete ℕ) (pulledBackModuleObjects Λ X) := by
  let J := AlgebraicGeometry.Scheme.ProEt.topology X
  let R := condensedRingObj Λ X
  let e := InternalAbelianSheafModule.sectionModuleEquivalence.{u + 1, u + 1, u} J R
  let S : Sheaf J RingCat.{u + 1} :=
    (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
      (InternalAbelianSheafModule.sectionRingSheaf.{u + 1, u + 1, u} J R)
  have := AlgebraicGeometry.Scheme.ProEt.products_exact.{u, 0, 0} X S ℕ
  exact HasExactLimitsOfShape.of_codomain_equivalence _ e.symm

namespace AlgebraicGeometry.ProEtale.CondensedRing

/-- The derived direct image of the canonical Postnikov cone is a homotopy limit cone,
and cohomology on the target preserves countable products. -/
theorem moduleObjectDerivedPushforward_postnikov_roos
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] {X Y : Scheme.{u}} (p : X ⟶ Y)
    (K : DerivedCategory (pulledBackModuleObjects Λ X)) :
    IsHomotopyLimit ((moduleObjectDerivedPushforward Λ p).mapCone
      (DerivedCategory.lowerPostnikovCone K)) ∧
    (∀ j : ℤ, PreservesLimitsOfShape (Discrete ℕ)
      (DerivedCategory.homologyFunctor (pulledBackModuleObjects Λ Y) j)) := by
  have hprod (Z : AlgebraicGeometry.Scheme.{u}) (j : ℤ) :
      PreservesLimitsOfShape (Discrete ℕ)
        (DerivedCategory.homologyFunctor (pulledBackModuleObjects Λ Z) j) := by
    let := exact_products Λ Z
    infer_instance
  let : HasCountableProducts (DerivedCategory (pulledBackModuleObjects Λ X)) :=
    ⟨fun J ↦ DerivedCategory.hasLimitsOfShape_discrete _ J⟩
  let F := CondensedRing.moduleObjectDerivedPushforward Λ p
  let : F.CommShift ℤ := by
    dsimp only [F, CondensedRing.moduleObjectDerivedPushforward]
    infer_instance
  let : F.IsTriangulated := by
    dsimp only [F, CondensedRing.moduleObjectDerivedPushforward]
    infer_instance
  let : F.IsRightAdjoint := by
    dsimp only [F, CondensedRing.moduleObjectDerivedPushforward]
    infer_instance
  exact ⟨(lower_postnikov_isHomotopyLimit (hprod X) K).map F, hprod Y⟩

end AlgebraicGeometry.ProEtale.CondensedRing
