/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Open.OpenExtensionFiniteTor
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Constructible.ProEtaleConstructibleOrigin
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOpenRestriction

/-!
# Bounds and étale origins of realized constructible towers

For a constructible finite-Tor tower `M`, the strict-system realization of `M` is bounded below,
and each of its levels admits an étale origin.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_isGE_realization`: the realization of a
  constructible tower is bounded below.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.boundedBelowTowers`: the towers whose realization is
  bounded below; constructible towers are among them.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.nonempty_origin_realization`: every level of the
  realization of a constructible tower has an étale origin.

## Implementation details

Bounds are detected levelwise, since the exact evaluations commute with homology and jointly
detect zero objects of strict systems. Origins are obtained from the fixed-coefficient
derived étale-origin theorem, via the intrinsic module equivalence.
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
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures
open ZeroObject

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- A bounded complex of finite-coefficient pro-étale module sheaves with constructible
homology is the realization of a complex with a fixed étale origin. -/
theorem exists_fixedEtaleOrigin (W : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]
    (K : proEtaleDerivedCategory W A)
    (hc : ∀ i : ℤ, IsConstructibleProEtaleModuleSheaf W A
      ((DerivedCategory.homologyFunctor _ i).obj K))
    (a b : ℤ) (hzero : ∀ i : ℤ, (i < a ∨ b < i) →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj K)) :
    ∃ L : DerivedCategory.Plus (Sheaf (ProEt.topology W)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))),
      Nonempty (FixedEtaleOriginWitness W (ULift.{u + 1, u} A) L) ∧
      Nonempty ((sfIntrinsicModuleEquivalence W A).functor.mapDerivedCategory.obj
        L.obj ≅ K) := by
  let F := sfIntrinsicModuleEquivalence W A
  let L := F.inverse.mapDerivedCategory.obj K
  let e : F.functor.mapDerivedCategory.obj L ≅ K := F.mapDerivedCategory.counitIso.app K
  have hz (i : ℤ) (hi : i < a ∨ b < i) :
      IsZero ((DerivedCategory.homologyFunctor _ i).obj L) := by
    apply F.functor.isZero_homologyFunctor_of_isZero_homologyFunctor_mapDerivedCategory_obj
    exact (hzero i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e)
  have hconstruct (i : ℤ) : ProEtale.IsConstructible (ULift.{u + 1, u} A)
      ((DerivedCategory.homologyFunctor _ i).obj L) := by
    apply (realization_constructible_iff W A _).mp
    let eH := ((F.functor.mapDerivedCategoryHomologyFunctorIso i).app L) ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso e
    rw [proEtaleModuleRestriction_constructible_iff]
    exact ProEtale.isConstructible_of_iso
      ((proEtaleModuleRestriction W A).mapIso eH.symm)
      ((proEtaleModuleRestriction_constructible_iff W A _).mp (hc i))
  obtain ⟨P, hP, ⟨ep⟩⟩ := ProEtale.fixedDerivedOrigin W (ULift.{u + 1, u} A)
    L hconstruct a b hz
  have hL : DerivedCategory.TStructure.t.plus L :=
    ⟨a, (DerivedCategory.isGE_iff L a).mpr (fun i hi ↦ hz i (Or.inl hi))⟩
  have hP' : DerivedCategory.TStructure.t.plus P := by
    obtain ⟨c, d, _, hb⟩ := hP.2
    exact ⟨c, (DerivedCategory.isGE_iff P c).mpr (fun i hi ↦ hb i (Or.inl hi))⟩
  exact ⟨⟨L, hL⟩, ⟨⟨⟨P, hP'⟩, ep⟩⟩, ⟨e⟩⟩

/-- A strict system is zero as soon as all of its level evaluations are zero. -/
theorem isZero_of_isZero_ev (b : SpTowerShriek.Base l E) {T : Scheme.{u}}
    (M : SpTowerShriek.S l E T) (h : ∀ n : ℕ, IsZero ((SpTowerShriek.ev l E T n).obj M)) :
    IsZero M := by
  have : IsIso (0 : M ⟶ 0) := isIso_of_isIso_ev l E b _ fun n ↦
    ⟨⟨0, (h n).eq_of_src _ _, ((Functor.map_isZero _ (isZero_zero _))).eq_of_src _ _⟩⟩
  exact (isZero_zero _).of_iso (asIso (0 : M ⟶ 0))

/-- The strict-system realization of a constructible tower is bounded below. -/
theorem exists_isGE_realization (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    {T : Scheme.{u}} {M : spDerivedCoefficientTowers l E T (q.abelian T)}
    (hM : spConstructibleTorTowers l E T (q.abelian T) M) :
    ∃ m : ℤ, ((realization l E b T (q.abelian T)).functor.obj M).IsGE m := by
  obtain ⟨_, a, _, _, _, _, _, h⟩ := hM
  refine ⟨a, (DerivedCategory.isGE_iff _ a).mpr fun i hi ↦ ?_⟩
  refine isZero_of_isZero_ev l E b _ fun n ↦ ?_
  exact ((h n).1 i (Or.inl hi)).of_iso
    (((SpTowerShriek.ev l E T n).mapDerivedCategoryHomologyFunctorIso i).app _ ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso ((levelComparison l E b q T n).app M))

/-- The towers on `T` whose strict-system realization is bounded below. -/
def boundedBelowTowers (b : SpTowerShriek.Base l E) (q : Coordinates l E b) (T : Scheme.{u}) :
    ObjectProperty (spDerivedCoefficientTowers l E T (q.abelian T)) :=
  fun X ↦ ∃ m : ℤ, ((realization l E b T (q.abelian T)).functor.obj X).IsGE m

/-- Constructible towers are bounded below. -/
theorem boundedBelowTowers_of_constructible (b : SpTowerShriek.Base l E)
    (q : Coordinates l E b) {T : Scheme.{u}} {M : spDerivedCoefficientTowers l E T (q.abelian T)}
    (hM : spConstructibleTorTowers l E T (q.abelian T) M) :
    boundedBelowTowers l E b q T M :=
  exists_isGE_realization l E b q hM

/-- Every level of the strict-system realization of a constructible tower has an étale
origin. -/
theorem nonempty_origin_realization (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    {T : Scheme.{u}} {M : spDerivedCoefficientTowers l E T (q.abelian T)}
    (hM : spConstructibleTorTowers l E T (q.abelian T) M) (n : ℕ) :
    Nonempty (SpTowerShriek.Origin l E b T n
      ((realization l E b T (q.abelian T)).functor.obj M)) := by
  obtain ⟨hc, a, b', _, _, _, _, h⟩ := hM
  obtain ⟨L, ⟨w⟩, ⟨e⟩⟩ := exists_fixedEtaleOrigin T (SpTowerShriek.R l E n)
    ((spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj M) (hc n).2.1 a b' (h n).1
  exact ⟨⟨L, e ≪≫ ((levelComparison l E b q T n).app M).symm, w⟩⟩

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
