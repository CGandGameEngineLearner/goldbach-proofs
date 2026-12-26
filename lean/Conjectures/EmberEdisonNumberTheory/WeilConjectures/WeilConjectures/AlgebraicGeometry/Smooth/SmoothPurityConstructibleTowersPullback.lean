/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersOpen
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleAlgebraicInverseImage
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleToposFunctorialityInverseImage
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension

/-!
# Pullback preserves constructible coefficient towers

Inverse image of module sheaves over a constant ring along an arbitrary morphism of schemes
preserves flatness. Hence the derived inverse image preserves every pro-étale Tor interval and
`spFiniteConstructibleTor`, and restriction of coefficient towers along an arbitrary morphism
preserves constructible finite-Tor towers, with the same uniform cohomological and Tor
intervals.

## Main statements

* `AlgebraicGeometry.Scheme.isFlatOnSite_constantRingPullback`: inverse image preserves flat
  module sheaves.
* `AlgebraicGeometry.ProEtale.spFiniteConstructibleTor_derivedPullback`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.spConstructibleTorTowers_pullback`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

/-- Inverse image of module sheaves over a constant ring along an arbitrary morphism of schemes
preserves flatness. -/
theorem isFlatOnSite_constantRingPullback (A : Type u) [CommRing A] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (M : proEtaleRingModules Y (proEtaleConstantRing Y A))
    (hM : SheafOfModules.IsFlatOnSite (J := ProEt.topology Y) (R := proEtaleConstantRing Y A) M) :
    SheafOfModules.IsFlatOnSite (J := ProEt.topology X) (R := proEtaleConstantRing X A)
      ((proEtaleConstantRingPullback A f).obj M) := by
  obtain ⟨I, hI⟩ := proEtaleAlgebraicInverseImage_exists f (proEtaleConstantRing Y A)
  have : PreservesFiniteLimits (proEtaleSheafInverseImage f (Type (u + 1))) :=
    (ProEtale.toposFunctorialityInverseImage f (𝟙 Y)).2.2.2.1
  have h := SheafOfModules.isFlat_ringedToposPullback.{_, _, _, _, u + 1, u + 1}
    (proEtaleSheafInverseImage f (Type (u + 1))) (proEtaleSheafDirectImage f (Type (u + 1)))
    (proEtaleSheafAdjunction f (Type (u + 1))) (SheafOfModules.inverseImageOfUniverses I)
    (proEtaleConstantRingComparison f A).hom M hM
  rw [← SheafOfModules.changeOfRings_eq_ofUniverses] at h
  change SheafOfModules.IsFlatOnSite (SheafOfModules.changeOfRings.{u, u + 1, u + 1} _
    ((proEtaleModuleInverseImage f _).obj M))
  rw [← hI]
  exact h

/-- Derived inverse image along an arbitrary morphism of schemes preserves every pro-étale Tor
interval, for any commutative coefficient ring. -/
theorem HasProEtaleTorAmplitude.derivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) {A : Type u}
    [CommRing A] {K : proEtaleDerivedCategory Y A} {a b : ℤ}
    (h : HasProEtaleTorAmplitude Y A K a b) :
    HasProEtaleTorAmplitude X A ((proEtaleConstantRingDerivedPullback A f).obj K) a b :=
  h.mapDerivedCategory (proEtaleConstantRingPullback A f)
    (isFlatOnSite_constantRingPullback A f)

@[deprecated (since := "2026-12-08")]
alias HasProEtaleTorAmplitude.constantRingDerivedPullback := HasProEtaleTorAmplitude.derivedPullback

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale

open AlgebraicGeometry.Scheme

/-- Derived inverse image along an arbitrary morphism of schemes preserves
`spFiniteConstructibleTor`, for any finite coefficient ring. -/
theorem spFiniteConstructibleTor_derivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) {A : Type u}
    [CommRing A] [Finite A] {K : proEtaleDerivedCategory Y A}
    (hK : spFiniteConstructibleTor Y A K) :
    spFiniteConstructibleTor X A ((proEtaleConstantRingDerivedPullback A f).obj K) :=
  spFiniteConstructibleTor_mapDerivedCategory (proEtaleConstantRingPullback A f)
    (isConstructibleProEtaleModuleSheaf_constantRingPullback A f)
    (fun _ _ _ h ↦ h.derivedPullback f) hK

@[deprecated (since := "2026-12-08")]
alias spFiniteConstructibleTor_constantRingDerivedPullback :=
  spFiniteConstructibleTor_derivedPullback

namespace SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- Restriction along an arbitrary morphism of schemes preserves constructible finite-Tor
towers, with the same uniform cohomological and Tor intervals. -/
theorem spConstructibleTorTowers_pullback (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {U T : Scheme.{u}}
    (f : U ⟶ T) {M : spDerivedCoefficientTowers l E T (q.abelian T)}
    (hM : spConstructibleTorTowers l E T (q.abelian T) M) :
    spConstructibleTorTowers l E U (q.abelian U) ((etalePullback l E b o q f).obj M) := by
  obtain ⟨hlev, a₁, a₂, c, d, ha, hcd, hbd⟩ := hM
  refine ⟨fun n ↦ ?_, a₁, a₂, c, d, ha, hcd, fun n ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · exact spFiniteConstructibleTor_of_iso _ (etalePullbackEvaluationIso l E b o q f n M).symm
      (spFiniteConstructibleTor_derivedPullback f (hlev n))
  · exact (Functor.isZero_homologyFunctor_mapDerivedCategory_obj
      (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f) ((hbd n).1 i hi)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (etalePullbackEvaluationIso l E b o q f n M))
  · exact ((hbd n).2.derivedPullback f).of_iso
      (etalePullbackEvaluationIso l E b o q f n M).symm

@[deprecated (since := "2026-12-08")]
alias spConstructibleTorTowers_etalePullback := spConstructibleTorTowers_pullback

end SpTowerCalculus

end AlgebraicGeometry.ProEtale
