/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerClopen
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryNatTransAdditive

/-!
# Restriction of the clopen projection

Let `s : X ⟶ P` be an open immersion which is also a closed immersion. The projection
`C ⟶ s_! s^* C` of `clopenProjection` restricts along `s` to the open unit
`s^* C ⟶ s^* s_! s^* C`.

## Main statements

* `CategoryTheory.Adjunction.mapDerivedCategoryNatTrans_left_triangle`: the left triangle
  identity for the termwise unit and counit of an adjunction of exact functors.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.pull_map_clopenProjection_app`: `s^*` of the
  clopen projection at `C` is the open unit at `s^* C`.

## Implementation details

The clopen projection is the termwise unit `C ⟶ s_* s^* C` followed by the inverse of the
comparison `s_! s^* C ⟶ s_* s^* C`, which is the termwise unit at `s_! s^* C` followed by `s_*`
of the inverse open unit. After `s^*`, the termwise units are split by the termwise counit
`s^* s_* ⟶ 𝟭`, by the triangle identity of `s^* ⊣ s_*`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Reuse the inherited coefficient-universe sheafification instead of small-site transport.
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {f : C ⥤ D} {g : D ⥤ C} [f.Additive] [g.Additive]
  [PreservesFiniteLimits f] [PreservesFiniteColimits f]
  [PreservesFiniteLimits g] [PreservesFiniteColimits g] (adj : f ⊣ g)

@[reassoc]
private lemma mapDerivedCategoryIdIso_inv_app_Q_obj' (K : CochainComplex C ℤ) :
    (Functor.mapDerivedCategoryIdIso C).inv.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).inv.app K) ≫
        (𝟭 C).mapDerivedCategoryFactors.inv.app K := by
  rw [← cancel_epi ((Functor.mapDerivedCategoryIdIso C).hom.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app, Functor.mapDerivedCategoryIdIso_hom_app]
  simp only [Category.assoc, ← DerivedCategory.Q.map_comp_assoc, Iso.hom_inv_id_app]
  erw [DerivedCategory.Q.map_id, Category.id_comp, Iso.hom_inv_id_app]
  rfl

@[reassoc]
private lemma mapDerivedCategoryCompIso_inv_app_Q_obj' (K : CochainComplex C ℤ) :
    (Functor.mapDerivedCategoryCompIso f g).inv.app (DerivedCategory.Q.obj K) =
      (f ⋙ g).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Iso.refl (f ⋙ g))
          (ComplexShape.up ℤ)).inv.app K) ≫
        g.mapDerivedCategoryFactors.inv.app
          ((f.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        g.mapDerivedCategory.map (f.mapDerivedCategoryFactors.inv.app K) := by
  rw [← Functor.mapDerivedCategoryCompIso_fac]
  simp [← DerivedCategory.Q.map_comp_assoc, ← Functor.map_comp]

/-- The termwise counit `D(g) ⋙ D(f) ⟶ 𝟭` of an adjunction of exact functors on the image of
a cochain complex. -/
@[reassoc]
lemma mapDerivedCategoryNatTrans_counit_app_Q_obj (L : CochainComplex D ℤ) :
    (Functor.mapDerivedCategoryCompIso g f).hom.app (DerivedCategory.Q.obj L) ≫
        (Functor.mapDerivedCategoryNatTrans adj.counit).app (DerivedCategory.Q.obj L) ≫
        (Functor.mapDerivedCategoryIdIso D).hom.app (DerivedCategory.Q.obj L) =
      f.mapDerivedCategory.map (g.mapDerivedCategoryFactors.hom.app L) ≫
        f.mapDerivedCategoryFactors.hom.app
          ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Iso.refl (g ⋙ f))
          (ComplexShape.up ℤ)).hom.app L ≫
          (NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app L ≫
          (Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℤ)).hom.app L) := by
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj,
    Functor.mapDerivedCategoryNatTrans_app_Q_obj, Functor.mapDerivedCategoryIdIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, DerivedCategory.Q.map_comp]

/-- The termwise unit `𝟭 ⟶ D(f) ⋙ D(g)` of an adjunction of exact functors on the image of a
cochain complex. -/
@[reassoc]
lemma mapDerivedCategoryNatTrans_unit_app_Q_obj (K : CochainComplex C ℤ) :
    (Functor.mapDerivedCategoryIdIso C).inv.app (DerivedCategory.Q.obj K) ≫
        (Functor.mapDerivedCategoryNatTrans adj.unit).app (DerivedCategory.Q.obj K) ≫
        (Functor.mapDerivedCategoryCompIso f g).inv.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).inv.app K ≫
          (NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app K ≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (f ⋙ g))
            (ComplexShape.up ℤ)).inv.app K) ≫
        g.mapDerivedCategoryFactors.inv.app
          ((f.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        g.mapDerivedCategory.map (f.mapDerivedCategoryFactors.inv.app K) := by
  rw [mapDerivedCategoryIdIso_inv_app_Q_obj', Functor.mapDerivedCategoryNatTrans_app_Q_obj,
    mapDerivedCategoryCompIso_inv_app_Q_obj']
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, DerivedCategory.Q.map_comp]

private lemma mapDerivedCategoryNatTrans_left_triangle_Q_obj (K : CochainComplex C ℤ) :
    f.mapDerivedCategory.map
        ((Functor.mapDerivedCategoryIdIso C).inv.app (DerivedCategory.Q.obj K) ≫
        (Functor.mapDerivedCategoryNatTrans adj.unit).app (DerivedCategory.Q.obj K) ≫
        (Functor.mapDerivedCategoryCompIso f g).inv.app (DerivedCategory.Q.obj K)) ≫
      (Functor.mapDerivedCategoryCompIso g f).hom.app
          (f.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        (Functor.mapDerivedCategoryNatTrans adj.counit).app
          (f.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        (Functor.mapDerivedCategoryIdIso D).hom.app
          (f.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) = 𝟙 _ := by
  have hε := ((Functor.mapDerivedCategoryCompIso g f).hom ≫
      Functor.mapDerivedCategoryNatTrans adj.counit ≫
        (Functor.mapDerivedCategoryIdIso D).hom).naturality (f.mapDerivedCategoryFactors.hom.app K)
  simp only [NatTrans.comp_app, Functor.comp_map, Functor.id_map, Functor.comp_obj,
    Category.assoc] at hε
  rw [← cancel_mono (f.mapDerivedCategoryFactors.hom.app K), Category.assoc, Category.assoc,
    Category.assoc, ← hε, mapDerivedCategoryNatTrans_unit_app_Q_obj,
    mapDerivedCategoryNatTrans_counit_app_Q_obj]
  simp only [Functor.map_comp, Category.assoc]
  rw [← f.mapDerivedCategory.map_comp_assoc (g.mapDerivedCategory.map _),
    ← g.mapDerivedCategory.map_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Functor.map_id, Functor.map_id, Category.id_comp,
    ← f.mapDerivedCategory.map_comp_assoc (g.mapDerivedCategoryFactors.inv.app _),
    Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Functor.map_id, Category.id_comp]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp]
  erw [f.mapDerivedCategoryFactors.hom.naturality_assoc]
  have hc : (f.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).inv.app K ≫
        (NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app K ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (f ⋙ g))
          (ComplexShape.up ℤ)).inv.app K) ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (g ⋙ f)) (ComplexShape.up ℤ)).hom.app
          ((f.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app
          ((f.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℤ)).hom.app
          ((f.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) = 𝟙 _ := by
    ext n
    simp
  rw [Functor.comp_map, ← DerivedCategory.Q.map_comp, hc, Category.id_comp]
  erw [DerivedCategory.Q.map_id, Category.comp_id]
  rfl

/-- The left triangle identity for the termwise derived unit `𝟭 ⟶ D(f) ⋙ D(g)` and counit
`D(g) ⋙ D(f) ⟶ 𝟭` of an adjunction `f ⊣ g` of exact functors. -/
lemma mapDerivedCategoryNatTrans_left_triangle (M : DerivedCategory C) :
    f.mapDerivedCategory.map ((Functor.mapDerivedCategoryIdIso C).inv.app M ≫
        (Functor.mapDerivedCategoryNatTrans adj.unit).app M ≫
        (Functor.mapDerivedCategoryCompIso f g).inv.app M) ≫
      (Functor.mapDerivedCategoryCompIso g f).hom.app (f.mapDerivedCategory.obj M) ≫
        (Functor.mapDerivedCategoryNatTrans adj.counit).app (f.mapDerivedCategory.obj M) ≫
        (Functor.mapDerivedCategoryIdIso D).hom.app (f.mapDerivedCategory.obj M) = 𝟙 _ := by
  have h : Functor.whiskerRight ((Functor.mapDerivedCategoryIdIso C).inv ≫
      Functor.mapDerivedCategoryNatTrans adj.unit ≫ (Functor.mapDerivedCategoryCompIso f g).inv)
        f.mapDerivedCategory ≫ Functor.whiskerLeft f.mapDerivedCategory
          ((Functor.mapDerivedCategoryCompIso g f).hom ≫
            Functor.mapDerivedCategoryNatTrans adj.counit ≫
              (Functor.mapDerivedCategoryIdIso D).hom) = 𝟙 f.mapDerivedCategory := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) fun K ↦ ?_
    simpa using mapDerivedCategoryNatTrans_left_triangle_Q_obj adj K
  simpa using NatTrans.congr_app h M

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

/-- The termwise counit `s^* s_* ⟶ 𝟭` of an open immersion `s` with exact direct image. -/
def clopenCounit {X P : Scheme.{u}} (s : X ⟶ P) [IsOpenImmersion s]
    [PreservesFiniteLimits (o.geometry s).push] [PreservesFiniteColimits (o.geometry s).push] :
    (o.geometry s).push.mapDerivedCategory ⋙ SpTowerShriek.pull l E b (o.geometry s) ⟶
      𝟭 (SpTowerShriek.D l E X) :=
  (Functor.mapDerivedCategoryCompIso (o.geometry s).push (o.geometry s).pull).hom ≫
    SpTowerShriek.deriveMap l E (o.geometry s).ordinaryAdjunction.counit ≫
    (Functor.mapDerivedCategoryIdIso _).hom

/-- The termwise unit `C ⟶ s_* s^* C` is split by the termwise counit after restriction. -/
theorem pull_map_clopenUnit_app_comp_clopenCounit_app {X P : Scheme.{u}} (s : X ⟶ P)
    [IsOpenImmersion s]
    [PreservesFiniteLimits (o.geometry s).push] [PreservesFiniteColimits (o.geometry s).push]
    (M : SpTowerShriek.D l E P) :
    (SpTowerShriek.pull l E b (o.geometry s)).map ((clopenUnit l E b o s).app M) ≫
      (clopenCounit l E b o s).app ((SpTowerShriek.pull l E b (o.geometry s)).obj M) = 𝟙 _ :=
  (o.geometry s).ordinaryAdjunction.mapDerivedCategoryNatTrans_left_triangle M

variable {X P : Scheme.{u}} (s : X ⟶ P) [IsOpenImmersion s] [IsClosedImmersion s]
  [PreservesFiniteLimits (o.geometry s).push] [PreservesFiniteColimits (o.geometry s).push]

/-- The clopen projection followed by the comparison `s_! s^* C ⟶ s_* s^* C` is the termwise
unit `C ⟶ s_* s^* C`. -/
@[reassoc]
theorem clopenProjection_app_comp_clopenComparison_app {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x)
    (C : (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E P)).plus.FullSubcategory) :
    (clopenProjection l E b o s hL).app C ≫
        (clopenComparison l E b o s).app ((SpTowerShriek.pull l E b (o.geometry s)).obj C.obj) =
      (clopenUnit l E b o s).app C.obj := by
  simp only [clopenProjection, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.whiskerLeft_app, NatIso.ofComponents_inv_app, clopenComparisonIso, Category.assoc,
    Category.id_comp]
  erw [Iso.inv_hom_id]
  exact Category.comp_id _

/-- **Restriction of the clopen projection.** `s^*` of the projection `C ⟶ s_! s^* C` followed
by the inverse open unit is the identity of `s^* C`. -/
theorem pull_map_clopenProjection_app_comp_openDerivedUnitIso_inv_app
    {x : SpTowerShriek.OpenExchange l E b o} (hL : SpTowerShriek.Laws l E b o x)
    (C : (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E P)).plus.FullSubcategory) :
    (SpTowerShriek.pull l E b (o.geometry s)).map ((clopenProjection l E b o s hL).app C) ≫
        (openDerivedUnitIso l E b o s).inv.app
          ((SpTowerShriek.pull l E b (o.geometry s)).obj C.obj) = 𝟙 _ := by
  set N := (SpTowerShriek.pull l E b (o.geometry s)).obj C.obj
  have h₁ := congrArg (SpTowerShriek.pull l E b (o.geometry s)).map
    (clopenProjection_app_comp_clopenComparison_app l E b o s hL C)
  rw [Functor.map_comp, clopenComparison_app, Functor.map_comp] at h₁
  have h₂ := pull_map_clopenUnit_app_comp_clopenCounit_app l E b o s C.obj
  have h₃ := pull_map_clopenUnit_app_comp_clopenCounit_app l E b o s
    ((SpTowerShriek.openD l E b (o.openOp s)).obj N)
  have h₄ := (clopenCounit l E b o s).naturality ((openDerivedUnitIso l E b o s).inv.app N)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h₄
  calc _ = (SpTowerShriek.pull l E b (o.geometry s)).map
        ((clopenProjection l E b o s hL).app C) ≫
        (SpTowerShriek.pull l E b (o.geometry s)).map
          ((clopenUnit l E b o s).app ((SpTowerShriek.openD l E b (o.openOp s)).obj N)) ≫
        (clopenCounit l E b o s).app _ ≫ (openDerivedUnitIso l E b o s).inv.app N := by
        rw [reassoc_of% h₃]
    _ = (SpTowerShriek.pull l E b (o.geometry s)).map ((clopenUnit l E b o s).app C.obj) ≫
        (clopenCounit l E b o s).app N := by
        rw [← h₄, ← h₁, Category.assoc, Category.assoc]
    _ = 𝟙 _ := h₂

/-- **Restriction of the clopen projection.** `s^*` of the projection `C ⟶ s_! s^* C` is the open
unit `s^* C ⟶ s^* s_! s^* C`. -/
theorem pull_map_clopenProjection_app {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x)
    (C : (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E P)).plus.FullSubcategory) :
    (SpTowerShriek.pull l E b (o.geometry s)).map ((clopenProjection l E b o s hL).app C) =
      (openDerivedUnitIso l E b o s).hom.app
        ((SpTowerShriek.pull l E b (o.geometry s)).obj C.obj) :=
  ((openDerivedUnitIso l E b o s).app _).comp_inv_eq_id.1
    (pull_map_clopenProjection_app_comp_openDerivedUnitIso_inv_app l E b o s hL C)

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
