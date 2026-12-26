/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Cartier.CartierReductionDataSupplement
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Cartier.CartierReductionDataSupplement

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SupportedIntegralResidueSequence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Ordinary.OrdinarySupportedKummerBoundarySupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.ConstantSheafOver
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Finite.Exact
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Coinduce
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ResidueQuotientDerivedUnit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModulesSupplement
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ExactFunctorDerivedUnit
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Data.ZMod.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.Whiskering
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.DerivedBaseChange
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Reduction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DivisibleReduction.DivisibleExtensionDerivedReductionSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.BaseChange.DerivedForget
import Mathlib.CategoryTheory.Abelian.ShortExact

/-! # Cartier reduction and site comparison

## References

* Stacks Project, Tags 0152, 06YY, 0GLZ
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
attribute [local instance] AlgebraicGeometry.cartierEtaleAbSheafify
  WeilConjectures.sfAbSheafify AlgebraicGeometry.cartierEtaleModuleSheafify
  AlgebraicGeometry.cartierProModuleSheafify AlgebraicGeometry.cartierEtaleAbHasExt
  AlgebraicGeometry.ProEtale.geoCartierIntegralExt AlgebraicGeometry.Etale.hasExt_sheaf_moduleCat
  AlgebraicGeometry.ProEtale.geoCartierModuleExt
namespace AlgebraicGeometry.ProEtale
attribute [local irreducible] comparisonUpperStar cartierUnitsComparison
  cartierRootsComparison cartierRootsIso cartierEtaleKummerUnit cartierProKummerUnit
  cartierProIntegralGenerator cartierProRootMap cartierReducedEtale cartierReducedPro
  CartierEtaleReductionSpec CartierProReductionSpec cartierResidueReducedPro

/-- For a closed immersion i:D→Z and n>0, the normalized supported integral generator
i_*Z_D→forget(i_*(ULift(Z/n))_D) on the pro-etale site has the unbounded DerivedUnit
property. -/
theorem pro_integral_residue_derived_unit (n : ℕ) (hn : 0 < n)
    {D Z : Scheme.{u}} (i : D ⟶ Z) [IsClosedImmersion i] :
    (cartierForget (ULift.{u + 1} (ZMod n)) Z).DerivedUnit
      ((lowerStar AddCommGrpCat.{u + 1} i).obj
        ((constantSheaf (Scheme.ProEt.topology D) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
      ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod n))) i).obj
        (geoCartierConstant (ULift.{u + 1} (ZMod n)) D))
      (cartierProIntegralGenerator (ULift.{u + 1} (ZMod n)) i) := by
  let R := ULift.{u + 1} (ZMod n)
  let : NeZero n := ⟨hn.ne'⟩
  let F := comparisonUpperStar AddCommGrpCat.{u + 1} Z
  let η := Etale.supportedIntegralGenerator R i
  obtain ⟨w, hw⟩ := Etale.supported_integral_residue_sequence i n hn
  let S := ShortComplex.mk (n • 𝟙 _) η w
  let a := cartierIntegralSourceIso i
  have : IsIso (geoCartierSourceComparison R i) := cartierSourceComparison_isIso R i
  let b := (forgetComparisonIso R Z).app
      ((Etale.lowerStar (ModuleCat.{u + 1} R) i).obj (Etale.ordinaryFiniteConstant R D)) ≪≫
    (cartierForget R Z).mapIso (asIso (geoCartierSourceComparison R i))
  have hb : b.hom = cartierForgetComparison R Z
      ((Etale.lowerStar (ModuleCat.{u + 1} R) i).obj (Etale.ordinaryFiniteConstant R D)) ≫
        (cartierForget R Z).map (geoCartierSourceComparison R i) := by
    dsimp only [b, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.app_hom]
    rw [forgetComparisonIso_hom]
    rfl
  have hgen : cartierProIntegralGenerator R i = a.inv ≫ F.map η ≫ b.hom := by
    rw [hb]
    unfold cartierProIntegralGenerator
    rfl
  have wp : (n • 𝟙 _) ≫ cartierProIntegralGenerator R i = 0 := by
    rw [hgen]
    calc
      (n • 𝟙 _) ≫ (a.inv ≫ F.map η ≫ b.hom) =
          a.inv ≫ (F.map (n • 𝟙 _) ≫ F.map η) ≫ b.hom := by
        simp only [F.map_nsmul, F.map_id, Preadditive.nsmul_comp,
          Preadditive.comp_nsmul, Category.id_comp, Category.assoc]
        simp only [← Category.assoc]
        erw [Category.comp_id]
      _ = 0 := by rw [← F.map_comp, w, F.map_zero, zero_comp, comp_zero]
  let S' := ShortComplex.mk (n • 𝟙 _) (cartierProIntegralGenerator R i) wp
  let e : S.map F ≅ S' := by
    refine ShortComplex.isoMk a a b ?_ ?_
    · change a.hom ≫ (n • 𝟙 _) = F.map (n • 𝟙 _) ≫ a.hom
      simp only [F.map_nsmul, F.map_id, Preadditive.nsmul_comp,
        Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
    · change a.hom ≫ cartierProIntegralGenerator R i = F.map η ≫ b.hom
      rw [hgen]
      simp only [Iso.hom_inv_id_assoc]
  have hS' := ShortComplex.shortExact_of_iso e (hw.map_of_exact F)
  exact CategoryTheory.Sheaf.ConstantResidue.quotient_derived_unit
    (Scheme.ProEt.topology Z) n hn _ _ (cartierProIntegralGenerator R i) wp hS'
end AlgebraicGeometry.ProEtale
