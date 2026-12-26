/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerIdentity

/-!
# Clopen immersions of strict towers

Let `s : X ⟶ P` be an open immersion which is also a closed immersion. For the recorded
operations `o` on strict varying-coefficient towers, satisfying the compact-support laws, the
extension by zero along `s` agrees with the termwise direct image along `s` on bounded below
towers. This gives a natural projection `C ⟶ s_! s^* C` onto the clopen part of a bounded below
tower `C` on `P`.

## Main statements

* `exists_isOpenImmersion_range_eq_compl_of_isClosedImmersion`:
  the complement of a clopen immersion is the range of a quasi-compact open immersion.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_clopenComparison_app`: the comparison
  `s_! N ⟶ s_* N` is an isomorphism on bounded below towers.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.clopenProjection`: the projection
  `C ⟶ s_! s^* C` on bounded below towers.

## Implementation details

The comparison `s_! N ⟶ s_* N` is the termwise unit `s_! N ⟶ s_* s^* s_! N` followed by the
inverse of the open unit `N ≅ s^* s_! N`. Let `a` be the open immersion onto the complement of
`s`. The localization triangle `a_! a^* C ⟶ C ⟶ s_* s^* C ⟶` for `C = s_! N` has first vertex
zero, since `a^* s_! N` is an extension by zero from the empty scheme `U ×_P X`. Hence the
termwise unit at `s_! N` is invertible.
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
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

/-- The complement of the range of a morphism which is both an open and a closed immersion is
the range of a quasi-compact open immersion. -/
theorem exists_isOpenImmersion_range_eq_compl_of_isClosedImmersion {X P : Scheme.{u}}
    (s : X ⟶ P) [IsOpenImmersion s] [IsClosedImmersion s] :
    ∃ (U : Scheme.{u}) (a : U ⟶ P), IsOpenImmersion a ∧ QuasiCompact a ∧
      Set.range a = (Set.range s)ᶜ := by
  let W : P.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hW : Set.range W.ι = (Set.range s)ᶜ := by
    rw [Scheme.Opens.range_ι]
    rfl
  refine ⟨W, W.ι, inferInstance, ⟨fun V _ hV ↦ ?_⟩, hW⟩
  have hc : Topology.IsClosedEmbedding W.ι :=
    ⟨W.ι.isOpenEmbedding.isEmbedding, by
      rw [hW]
      exact s.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  exact hc.isCompact_preimage hV

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

section Clopen

variable {X P : Scheme.{u}} (s : X ⟶ P) [IsOpenImmersion s]

/-- The termwise direct image of systems along a clopen immersion is exact. -/
theorem preservesFiniteLimits_and_preservesFiniteColimits_push [IsClosedImmersion s]
    {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) :
    PreservesFiniteLimits (o.geometry s).push ∧ PreservesFiniteColimits (o.geometry s).push := by
  obtain ⟨U, a, _, _, hc⟩ := exists_isOpenImmersion_range_eq_compl_of_isClosedImmersion s
  obtain ⟨d⟩ := hL.localization s a hc
  exact ⟨d.closedLimits, d.closedColimits⟩

variable [PreservesFiniteLimits (o.geometry s).push] [PreservesFiniteColimits (o.geometry s).push]

/-- The termwise unit `C ⟶ s_* s^* C` of the clopen immersion `s`. -/
def clopenUnit :
    𝟭 (SpTowerShriek.D l E P) ⟶
      SpTowerShriek.pull l E b (o.geometry s) ⋙ (o.geometry s).push.mapDerivedCategory :=
  (Functor.mapDerivedCategoryIdIso _).inv ≫
    SpTowerShriek.deriveMap l E (o.geometry s).ordinaryAdjunction.unit ≫
    (Functor.mapDerivedCategoryCompIso (o.geometry s).pull (o.geometry s).push).inv

/-- The unit `N ≅ s^* s_! N` of the open adjunction, as an isomorphism. -/
def openDerivedUnitIso {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] :
    𝟭 (SpTowerShriek.D l E U) ≅
      SpTowerShriek.openD l E b (o.openOp j) ⋙ SpTowerShriek.pull l E b (o.geometry j) :=
  haveI : IsIso (o.openOp j).derivedAdjunction.unit := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact isIso_open_derivedAdjunction_unit l E b (o.openOp j)
  asIso (o.openOp j).derivedAdjunction.unit

/-- The comparison `s_! N ⟶ s_* N`: the termwise unit followed by the inverse open unit. -/
def clopenComparison :
    SpTowerShriek.openD l E b (o.openOp s) ⟶ (o.geometry s).push.mapDerivedCategory :=
  Functor.whiskerLeft _ (clopenUnit l E b o s) ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (openDerivedUnitIso l E b o s).inv _ ≫ (Functor.leftUnitor _).hom

/-- The comparison `s_! N ⟶ s_* N` is the termwise unit at `s_! N` followed by `s_*` of the inverse
open unit. -/
theorem clopenComparison_app (N : SpTowerShriek.D l E X) :
    (clopenComparison l E b o s).app N =
      (clopenUnit l E b o s).app ((SpTowerShriek.openD l E b (o.openOp s)).obj N) ≫
        (o.geometry s).push.mapDerivedCategory.map
          ((openDerivedUnitIso l E b o s).inv.app N) := by
  simp only [clopenComparison, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)

/-- The comparison `s_! N ⟶ s_* N` is an isomorphism on bounded below towers. -/
theorem isIso_clopenComparison_app [IsClosedImmersion s] {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) {N : SpTowerShriek.D l E X}
    (hN : DerivedCategory.TStructure.t.plus N) :
    IsIso ((clopenComparison l E b o s).app N) := by
  rw [clopenComparison_app]
  obtain ⟨U, a, _, _, hc⟩ := exists_isOpenImmersion_range_eq_compl_of_isClosedImmersion s
  obtain ⟨d⟩ := hL.localization s a hc
  obtain ⟨m, hm⟩ := hN
  have := hm
  let C := (SpTowerShriek.openD l E b (o.openOp s)).obj N
  have hC : DerivedCategory.TStructure.t.plus C :=
    ⟨m, (o.openOp s).extension.isGE_mapDerivedCategory_obj _ m⟩
  obtain ⟨δ, hT, -⟩ := d.triangle ⟨C, hC⟩
  have hdisj : Disjoint (Set.range s) (Set.range a) := by
    rw [hc]
    exact disjoint_compl_right
  have := Scheme.isEmpty_pullback s a hdisj
  have hZ : IsZero ((SpTowerShriek.pull l E b (o.geometry a)).obj C) := by
    refine IsZero.of_iso ?_ ((x.exchange (Limits.pullback.fst s a)
      (Limits.pullback.snd s a) s a (IsPullback.of_hasPullback s a)).app N)
    exact (SpTowerShriek.openD l E b (o.openOp _)).map_isZero (isZero_of_isEmpty l E b o hL
      ⟨(SpTowerShriek.pull l E b (o.geometry (Limits.pullback.fst s a))).obj N,
        ⟨m, (o.geometry (Limits.pullback.fst s a)).pull.isGE_mapDerivedCategory_obj _ m⟩⟩)
  have h₂ := (Triangle.isZero₁_iff_isIso₂ _ hT).1
    ((SpTowerShriek.openD l E b (o.openOp a)).map_isZero hZ)
  have : IsIso ((clopenUnit l E b o s).app C) := h₂
  infer_instance

/-- The comparison `s_! N ≅ s_* N` on bounded below towers. -/
def clopenComparisonIso [IsClosedImmersion s] {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) :
    DerivedCategory.TStructure.t.plus.ι ⋙ SpTowerShriek.openD l E b (o.openOp s) ≅
      DerivedCategory.TStructure.t.plus.ι ⋙ (o.geometry s).push.mapDerivedCategory :=
  NatIso.ofComponents
    (fun N ↦ haveI := isIso_clopenComparison_app l E b o s hL N.property
      asIso ((clopenComparison l E b o s).app N.obj))
    (fun f ↦ (clopenComparison l E b o s).naturality f.hom)

/-- Restriction to `X` as a functor of bounded below towers. -/
def clopenPullPlus :
    (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E P)).plus.FullSubcategory ⥤
      (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E X)).plus.FullSubcategory :=
  ObjectProperty.lift _ (DerivedCategory.TStructure.t.plus.ι ⋙
      SpTowerShriek.pull l E b (o.geometry s))
    fun C ↦ by
      obtain ⟨m, hm⟩ := C.property
      have : (DerivedCategory.TStructure.t.plus.ι.obj C).IsGE m := hm
      exact ⟨m, (o.geometry s).pull.isGE_mapDerivedCategory_obj _ m⟩

/-- **Projection onto a clopen part.** For a clopen immersion `s : X ⟶ P`, the natural map
`C ⟶ s_! s^* C` on bounded below towers `C` on `P`: the termwise unit `C ⟶ s_* s^* C` followed
by the inverse of `s_! ≅ s_*`. -/
def clopenProjection [IsClosedImmersion s] {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) :
    DerivedCategory.TStructure.t.plus.ι ⟶
      DerivedCategory.TStructure.t.plus.ι ⋙ SpTowerShriek.pull l E b (o.geometry s) ⋙
        SpTowerShriek.openD l E b (o.openOp s) :=
  (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E P)).plus.ι
      (clopenUnit l E b o s) ≫
    Functor.whiskerLeft (clopenPullPlus l E b o s) (clopenComparisonIso l E b o s hL).inv

end Clopen

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
