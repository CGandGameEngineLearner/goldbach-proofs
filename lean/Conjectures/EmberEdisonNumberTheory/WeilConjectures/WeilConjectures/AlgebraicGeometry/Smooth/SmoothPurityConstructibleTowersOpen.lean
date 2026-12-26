/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityOpenFiniteTor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension

/-!
# Open immersions preserve constructible coefficient towers

For a quasi-compact open immersion `j : U ⟶ T`, extension by zero of coefficient towers along
`j` preserves constructible finite-Tor towers, with the same uniform cohomological and Tor
intervals. Every level of the extension is the extension by zero of the level of the tower,
and the finite-level statement is
`AlgebraicGeometry.ProEtale.spFiniteConstructibleTor_sfIntrinsicDerivedOpen`. We also identify
the levels of restriction of towers; that restriction preserves constructible finite-Tor towers
is `AlgebraicGeometry.ProEtale.SpTowerCalculus.spConstructibleTorTowers_pullback`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.openExtensionEvaluationIso`: levels of open
  extension are extensions by zero of levels.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.etalePullbackEvaluationIso`: levels of the tower
  pullback are pullbacks of levels.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.spConstructibleTorTowers_openExtension`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 2048

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The level `n` evaluation of the open extension of a tower is the extension by zero of the
level `n` evaluation of the tower. -/
def openExtensionEvaluationIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {U T : Scheme.{u}}
    (j : U ⟶ T) [IsOpenImmersion j] (n : ℕ)
    (N : spDerivedCoefficientTowers l E U (q.abelian U)) :
    (spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj
        ((openExtension l E b o q j).obj N) ≅
      (sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).obj
        ((spDerivedCoefficientEvaluation l E U (q.abelian U) n).obj N) :=
  ((levelComparison l E b q T n).app _).symm ≪≫
    (SpTowerShriek.Ev l E T n).mapIso ((realization l E b T (q.abelian T)).counitIso.app _) ≪≫
    (SpTowerShriek.openEvaluation l E b (o.openOp j) n).app _ ≪≫
    (sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).mapIso
      ((levelComparison l E b q U n).app N)

/-- The level `n` evaluation of the pullback of a tower is the pullback of the level `n`
evaluation of the tower. -/
def etalePullbackEvaluationIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {U T : Scheme.{u}}
    (e : U ⟶ T) (n : ℕ) (M : spDerivedCoefficientTowers l E T (q.abelian T)) :
    (spDerivedCoefficientEvaluation l E U (q.abelian U) n).obj
        ((etalePullback l E b o q e).obj M) ≅
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).obj
        ((spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj M) :=
  ((levelComparison l E b q U n).app _).symm ≪≫
    (SpTowerShriek.Ev l E U n).mapIso ((realization l E b U (q.abelian U)).counitIso.app _) ≪≫
    ((o.geometry e).pullEvaluation n).app _ ≪≫
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).mapIso
      ((levelComparison l E b q T n).app M)

/-- Extension by zero along a quasi-compact open immersion preserves constructible
finite-Tor towers, with the same uniform cohomological and Tor intervals. -/
theorem spConstructibleTorTowers_openExtension (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {U T : Scheme.{u}}
    (j : U ⟶ T) [IsOpenImmersion j] [QuasiCompact j]
    {N : spDerivedCoefficientTowers l E U (q.abelian U)}
    (hN : spConstructibleTorTowers l E U (q.abelian U) N) :
    spConstructibleTorTowers l E T (q.abelian T) ((openExtension l E b o q j).obj N) := by
  obtain ⟨hlev, a₁, a₂, c, d, ha, hcd, hbd⟩ := hN
  refine ⟨fun n ↦ ?_, a₁, a₂, c, d, ha, hcd, fun n ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · exact spFiniteConstructibleTor_of_iso _ (openExtensionEvaluationIso l E b o q j n N).symm
      (spFiniteConstructibleTor_sfIntrinsicDerivedOpen j (hlev n))
  · exact (Functor.isZero_homologyFunctor_mapDerivedCategory_obj
      (sfIntrinsicExtensionByZero j (SpTowerShriek.R l E n)) ((hbd n).1 i hi)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (openExtensionEvaluationIso l E b o q j n N))
  · exact ((hbd n).2.sfIntrinsicDerivedOpen j).of_iso
      (openExtensionEvaluationIso l E b o q j n N).symm

end AlgebraicGeometry.ProEtale.SpTowerCalculus
