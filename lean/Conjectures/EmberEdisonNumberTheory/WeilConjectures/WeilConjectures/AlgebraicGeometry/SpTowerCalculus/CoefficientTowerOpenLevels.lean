/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerClopenUnit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerShriek.SmoothPurityStrictCompactificationComparisonData
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Exact.ExactLocalizationInverseMate
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.MapCounitOfUnitComp
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Exact.ExactLocalizationInverseMate
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ConstructibleExceptionalCoefficients.Finite.FiniteCoordinateCalculus
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerShriek.SmoothPurityStrictFiniteOpenExchangeFace

/-!
# Levels of the open adjunction of strict towers

Let `j : U ⟶ T` be an open immersion. This file computes the level `n` of the unit and counit
of the open adjunction `j_! ⊣ j^*` of strict towers, first in constant-ring coordinates and then
in fixed-scalar ("Sheaf") coordinates, where it becomes the adjunction
`Dj_! ⊣ Lj^*` of `ProEtale.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.pullEvaluation_eq_mapDerivedCategorySquareIso`:
  the derived inverse-image evaluation is the localization of the ordinary one.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_open_derivedAdjunction_unit_app` and
  `ev_map_open_derivedAdjunction_counit_app`: the levels of the open unit and counit are the
  unit and counit of the finite open adjunction `comparisonLevelOpenAdjunction`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.comparisonLevelOpenAdjunction_unit_app_realization`
  and `comparisonFiniteRealization_map_counit_app`: the finite open unit and counit in
  fixed-scalar coordinates.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_open_derivedAdjunction_unit_app_realization`:
  the level of the open unit in fixed-scalar coordinates.

## Implementation details

The open derived adjunction is the localization `exactLocalizationDerivedAdjunction` of the
ordinary open adjunction, since both units are the termwise unit. The level formula then follows
from the exact unit square of `FiniteCoordinateCalculus`, applied to the ordinary unit evaluation
`Open.unit_evaluation`. The counits are deduced from the units.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Reuse the inherited coefficient-universe sheafification instead of small-site transport.
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace CategoryTheory

/-- The unit of the localized exact adjunction is the termwise localization of the ordinary
unit. -/
theorem exactLocalizationDerivedAdjunction_unit {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (a : F ⊣ G) :
    (exactLocalizationDerivedAdjunction a).unit =
      (Functor.mapDerivedCategoryIdIso C).inv ≫ Functor.mapDerivedCategoryNatTrans a.unit ≫
        (Functor.mapDerivedCategoryCompIso F G).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) fun K ↦ ?_
  rw [exact_unit_app, NatTrans.comp_app, NatTrans.comp_app,
    Adjunction.mapDerivedCategoryNatTrans_unit_app_Q_obj]
  congr 2
  ext n
  simp

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

-- Equality elimination for the coefficient-dependent inverse-image data.
private theorem pullEvaluation_transport {X Y : Scheme.{u}} {f : X ⟶ Y} (n : ℕ)
    (C : ℕ → Sheaf (Scheme.ProEt.topology X) CommRingCat.{u + 1})
    (τC : ∀ m : ℕ, C (m + 1) ⟶ C m)
    (Pg : SpTowerShriek.S l E Y ⥤ SemilinearSections.Systems.{u + 1, u, u + 1}
      (Scheme.ProEt.topology X) C τC)
    [Pg.Additive] [PreservesFiniteLimits Pg] [PreservesFiniteColimits Pg]
    (Ln : SemilinearSections.Mod.{u + 1, u, u + 1}
      (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology X) (C n))
    (Rn : SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology X) (C n) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1}
        (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n))
    [Ln.Additive] [PreservesFiniteLimits Ln] [PreservesFiniteColimits Ln]
    (An : Ln ⊣ Rn)
    (cg : Pg ⋙ SemilinearSections.evaluation.{u + 1, u, u + 1}
        (Scheme.ProEt.topology X) C τC n ≅ SpTowerShriek.ev l E Y n ⋙ Ln)
    (pg : Pg.mapDerivedCategory ⋙
      SemilinearSections.e.{u + 1, u, u + 1} (Scheme.ProEt.topology X) C τC n ≅
        SpTowerShriek.Ev l E Y n ⋙ Ln.mapDerivedCategory)
    (hpg : pg = Functor.mapDerivedCategoryCompIso _ _ ≪≫
      Functor.mapDerivedCategoryNatIso cg ≪≫ (Functor.mapDerivedCategoryCompIso _ _).symm)
    (P : SpTowerShriek.S l E Y ⥤ SpTowerShriek.S l E X)
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (c : P ⋙ SpTowerShriek.ev l E X n ≅
      SpTowerShriek.ev l E Y n ⋙ proEtaleConstantRingPullback (SpTowerShriek.R l E n) f)
    (p : P.mapDerivedCategory ⋙ SpTowerShriek.Ev l E X n ≅
      SpTowerShriek.Ev l E Y n ⋙ proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f)
    (hC : C = SpTowerShriek.B l E X) (ht : HEq τC (SpTowerShriek.tau l E X))
    (hP : HEq P Pg) (hc : HEq c cg) (hp : HEq p pg)
    (hAn : HEq
      (⟨Ln, Rn, An⟩ :
        Σ L : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology X) (C n),
        Σ R : SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology X) (C n) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n), L ⊣ R)
      (⟨proEtaleConstantRingPullback (SpTowerShriek.R l E n) f,
        proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f,
        proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f⟩ :
        Σ L : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n),
        Σ R : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n), L ⊣ R)) :
    p = Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryNatIso c ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).symm := by
  subst C
  have ht' : τC = SpTowerShriek.tau l E X := eq_of_heq ht
  subst τC
  have hP' : P = Pg := eq_of_heq hP
  subst P
  have hL : Ln = proEtaleConstantRingPullback (SpTowerShriek.R l E n) f :=
    congrArg Sigma.fst (eq_of_heq hAn)
  subst Ln
  have hc' : c = cg := eq_of_heq hc
  subst c
  have hp' : p = pg := eq_of_heq hp
  subst p
  exact hpg

/-- The derived inverse-image evaluation of a recorded geometric operation is the termwise
localization of its ordinary evaluation. -/
theorem pullEvaluation_eq_mapDerivedCategorySquareIso {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : SpTowerShriek.Geometry l E b f) (n : ℕ) :
    g.pullEvaluation n = Functor.mapDerivedCategorySquareIso (g.ordinaryPullEvaluation n) :=
  pullEvaluation_transport l E n g.generic.coefficients g.generic.coefficientTransition
    g.generic.pull (g.generic.inverseImage n).modules (g.generic.levelPush n)
    (g.generic.levelAdjunction n) (g.generic.ordinaryPullEvaluation n)
    (g.generic.pullEvaluation n) (g.generic.pullEvaluation_model n) g.pull
    (g.ordinaryPullEvaluation n) (g.pullEvaluation n) g.coefficients g.transitions g.pull_eq
    (g.ordinaryPullEvaluation_eq n) (g.pullEvaluation_eq n) (g.levelAdjunction_eq n)

section Open

variable {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]

/-- The ordinary inverse-image evaluation recorded with the open operation is the one of the
geometric operation. -/
theorem open_ordinaryPullEvaluation_eq (n : ℕ) :
    (o.openOp j).ordinaryPullEvaluation n = (o.geometry j).ordinaryPullEvaluation n :=
  eq_of_heq (((o.openOp j).ordinaryPullEvaluation_eq n).trans
    ((o.geometry j).ordinaryPullEvaluation_eq n).symm)

/-- The derived adjunction of the open operation is the localization of its ordinary
adjunction. -/
theorem open_derivedAdjunction_unit :
    (o.openOp j).derivedAdjunction.unit =
      (exactLocalizationDerivedAdjunction (o.openOp j).ordinaryAdjunction).unit := by
  rw [(o.openOp j).unit_termwise, exactLocalizationDerivedAdjunction_unit]
  rfl

/-- **Level formula for the open unit.** At level `n`, the unit `K ⟶ j^* j_! K` of the open
adjunction of strict towers is the unit of the finite open adjunction, through the evaluations
of `j^*` and `j_!`. -/
@[reassoc]
theorem ev_map_open_derivedAdjunction_unit_app (n : ℕ) (K : SpTowerShriek.D l E U) :
    (SpTowerShriek.Ev l E U n).map ((o.openOp j).derivedAdjunction.unit.app K) ≫
        ((o.geometry j).pullEvaluation n).hom.app
          ((SpTowerShriek.openD l E b (o.openOp j)).obj K) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) j).map
          ((SpTowerShriek.openEvaluation l E b (o.openOp j) n).hom.app K) =
      (SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).unit.app
        ((SpTowerShriek.Ev l E U n).obj K) := by
  let _ := b.finite n
  let _ := sfIntrinsicExtensionByZero_additive j (SpTowerShriek.R l E n)
  let _ := sfIntrinsicExtensionByZero_preservesFiniteLimits j (SpTowerShriek.R l E n)
  let _ := sfIntrinsicExtensionByZero_preservesFiniteColimits j (SpTowerShriek.R l E n)
  have hβ (M : SpTowerShriek.S l E U) :
      (SpTowerShriek.finiteOpenAdjunction l E b j n).unit.app
          ((SpTowerShriek.ev l E U n).obj M) ≫
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) j).map
          (((o.openOp j).evaluation n).symm.hom.app M) =
      (SpTowerShriek.ev l E U n).map ((o.openOp j).ordinaryAdjunction.unit.app M) ≫
        ((o.geometry j).ordinaryPullEvaluation n).hom.app ((o.openOp j).extension.obj M) := by
    rw [← (o.openOp j).unit_evaluation n M, open_ordinaryPullEvaluation_eq]
    simp [← Functor.map_comp]
  have ht := ConstructibleExceptionalCoefficients.exact_unit_square
    (o.openOp j).ordinaryAdjunction (SpTowerShriek.finiteOpenAdjunction l E b j n)
    ((o.geometry j).ordinaryPullEvaluation n) ((o.openOp j).evaluation n).symm hβ K
  rw [← open_derivedAdjunction_unit, ← pullEvaluation_eq_mapDerivedCategorySquareIso] at ht
  have hs : (Functor.mapDerivedCategorySquareIso ((o.openOp j).evaluation n).symm).hom =
      (SpTowerShriek.openEvaluation l E b (o.openOp j) n).inv := by
    simp only [SpTowerShriek.openEvaluation, Functor.mapDerivedCategorySquareIso, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapDerivedCategoryNatIso_symm,
      Category.assoc]
  rw [hs] at ht
  rw [← Category.assoc, ← ht, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl


/-- **Level formula for the open counit.** At level `n`, the counit `j_! j^* M ⟶ M` of the open
adjunction of strict towers is the counit of the finite open adjunction, through the evaluations
of `j_!` and `j^*`. -/
theorem ev_map_open_derivedAdjunction_counit_app (n : ℕ) (M : SpTowerShriek.D l E T) :
    (SpTowerShriek.Ev l E T n).map ((o.openOp j).derivedAdjunction.counit.app M) =
      (SpTowerShriek.openEvaluation l E b (o.openOp j) n).hom.app
          ((SpTowerShriek.pull l E b (o.geometry j)).obj M) ≫
        (sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).map
          (((o.geometry j).pullEvaluation n).hom.app M) ≫
        (SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).counit.app
          ((SpTowerShriek.Ev l E T n).obj M) :=
  Adjunction.map_counit_app_of_unit_comp_eq (o.openOp j).derivedAdjunction
    (SpTowerShriek.comparisonLevelOpenAdjunction l E b j n) (SpTowerShriek.Ev l E U n)
    (SpTowerShriek.Ev l E T n) (SpTowerShriek.openEvaluation l E b (o.openOp j) n)
    ((o.geometry j).pullEvaluation n)
    (ev_map_open_derivedAdjunction_unit_app l E b o j n) M

/-- The open unit isomorphism `K ≅ j^* j_! K` is the unit of the open adjunction. -/
theorem openDerivedUnitIso_hom_app (K : SpTowerShriek.D l E U) :
    (openDerivedUnitIso l E b o j).hom.app K = (o.openOp j).derivedAdjunction.unit.app K :=
  rfl

/-- **Level formula for the open unit isomorphism.** At level `n`, the open unit isomorphism
`K ≅ j^* j_! K` is the unit of the finite open adjunction. -/
@[reassoc]
theorem ev_map_openDerivedUnitIso_hom_app (n : ℕ) (K : SpTowerShriek.D l E U) :
    (SpTowerShriek.Ev l E U n).map ((openDerivedUnitIso l E b o j).hom.app K) ≫
        ((o.geometry j).pullEvaluation n).hom.app
          ((SpTowerShriek.openD l E b (o.openOp j)).obj K) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) j).map
          ((SpTowerShriek.openEvaluation l E b (o.openOp j) n).hom.app K) =
      (SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).unit.app
        ((SpTowerShriek.Ev l E U n).obj K) :=
  ev_map_open_derivedAdjunction_unit_app l E b o j n K

/-- The finite open unit in fixed-scalar coordinates: under the realization `Ψ`, the unit of
`Dj_! ⊣ Lj^*` is the unit of the finite open adjunction. -/
@[reassoc]
theorem comparisonLevelOpenAdjunction_unit_app_realization (n : ℕ)
    (N : DerivedCategory (Sheaf (ProEt.topology U)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))))) :
    (SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).unit.app
        ((SpTowerShriek.comparisonFiniteRealization l E b U n).obj N) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) j).map
        ((SpTowerShriek.comparisonFiniteOpen l E b j n).inv.app N) =
    (SpTowerShriek.comparisonFiniteRealization l E b U n).map
        ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) j).unit.app N) ≫
      (SpTowerShriek.comparisonFinitePull l E b j n).hom.app
        ((openImmersionLowerShriek
          (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) j).mapDerivedCategory.obj
            N) :=
  SpTowerShriek.strict_finite_open_unit l E b j n N

/-- The finite open counit in fixed-scalar coordinates: under the realization `Ψ`, the counit
of `Dj_! ⊣ Lj^*` is the counit of the finite open adjunction. -/
theorem comparisonFiniteRealization_map_counit_app (n : ℕ)
    (N : DerivedCategory (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))))) :
    (SpTowerShriek.comparisonFiniteRealization l E b T n).map
        ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) j).counit.app N) =
      (SpTowerShriek.comparisonFiniteOpen l E b j n).hom.app
          ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
            j).leftDerivedFunctor.obj N) ≫
        (sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).map
          ((SpTowerShriek.comparisonFinitePull l E b j n).hom.app N) ≫
        (SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).counit.app
          ((SpTowerShriek.comparisonFiniteRealization l E b T n).obj N) := by
  refine Adjunction.map_counit_app_of_unit_comp_eq _ _ _ _ _ _ (fun X ↦ ?_) N
  erw [← comparisonLevelOpenAdjunction_unit_app_realization_assoc]
  rw [← Functor.map_comp]
  erw [Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- **Level formula for the open unit in fixed-scalar coordinates.** If the level `n` of
`K` is identified with the realization of `N` by `α`, the level `n` of the unit
`K ⟶ j^* j_! K` is the realization of the unit `N ⟶ Lj^* Dj_! N`. -/
theorem ev_map_open_derivedAdjunction_unit_app_realization (n : ℕ)
    (K : SpTowerShriek.D l E U)
    (N : DerivedCategory (Sheaf (ProEt.topology U)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))))
    (α : (SpTowerShriek.Ev l E U n).obj K ≅
      (SpTowerShriek.comparisonFiniteRealization l E b U n).obj N) :
    (SpTowerShriek.Ev l E U n).map ((o.openOp j).derivedAdjunction.unit.app K) ≫
        ((o.geometry j).pullEvaluation n).hom.app
          ((SpTowerShriek.openD l E b (o.openOp j)).obj K) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) j).map
          ((SpTowerShriek.openEvaluation l E b (o.openOp j) n).hom.app K ≫
            (sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).map α.hom ≫
            (SpTowerShriek.comparisonFiniteOpen l E b j n).inv.app N) =
      α.hom ≫ (SpTowerShriek.comparisonFiniteRealization l E b U n).map
          ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction
            (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) j).unit.app N) ≫
        (SpTowerShriek.comparisonFinitePull l E b j n).hom.app
          ((openImmersionLowerShriek
            (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) j).mapDerivedCategory.obj
              N) := by
  rw [Functor.map_comp, Functor.map_comp]
  have h1 := ev_map_open_derivedAdjunction_unit_app_assoc l E b o j n K
    ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) j).map
      ((sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).map α.hom) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) j).map
        ((SpTowerShriek.comparisonFiniteOpen l E b j n).inv.app N))
  have h2 := (SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).unit_naturality α.hom
  have h3 := comparisonLevelOpenAdjunction_unit_app_realization l E b j n N
  refine h1.trans (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans
    ((Category.assoc _ _ _).trans (congrArg (α.hom ≫ ·) h3)))
end Open

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
