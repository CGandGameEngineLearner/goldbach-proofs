/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersPullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersShift
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTwisting
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistLevels

/-!
# Tate twists of constructible coefficient towers

A twisting datum `t` for normalized Chern data on a scheme `T` is the tensor/Hom equivalence of
coefficient towers on `T` given by the Tate line `O_E/ℓ^•(1)`. We transport its derived functor
to the tower derived category `spDerivedCoefficientTowers`, and form the twisted pullback
`f^*(-)(1)[2]` along a morphism `f : X ⟶ Y`. For the projective line `q : ℙ¹_S ⟶ S` this is the
right adjoint of `Rq_*` on constructible towers.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerTwist`: the Tate twist `K ↦ K(1)` of towers.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistedPullback`: the functor `f^*(-)(1)[2]`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.spConstructibleTorTowers_towerTwist`: the Tate
  twist preserves constructible towers when `ℓ` is invertible.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.spConstructibleTorTowers_twistedPullback`: so does
  the twisted pullback.

## Implementation details

Constructibility of a tower is tested level by level, and the `n`-th level of `K(1)` is the
finite twist of the `n`-th level of `K` by a line that is locally free of rank one over
`O_E/ℓ^{n+1}` when `ℓ` is invertible (`spConstructibleTorTowers_realization_twist`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The Tate twist `K ↦ K(1)` of coefficient towers on `T`, given by a twisting datum for Chern
data on `T`. -/
def towerTwist (b : SpTowerShriek.Base l E) (q : Coordinates l E b) {T : Scheme.{u}}
    {c : SpTowerClasses.Chern l E T} (t : SpTowerClasses.Twisting l E c) :
    spDerivedCoefficientTowers l E T (q.abelian T) ⥤
      spDerivedCoefficientTowers l E T (q.abelian T) :=
  (realization l E b T (q.abelian T)).functor ⋙ t.T l E ⋙
    (realization l E b T (q.abelian T)).inverse

/-- If `ℓ` is invertible on `T`, the Tate twist preserves constructible finite-Tor towers. -/
theorem spConstructibleTorTowers_towerTwist (b : SpTowerShriek.Base l E)
    (q : Coordinates l E b) {T : Scheme.{u}} (hT : IsUnit (l : Γ(T, ⊤)))
    {c : SpTowerClasses.Chern l E T} (t : SpTowerClasses.Twisting l E c)
    {K : spDerivedCoefficientTowers l E T (q.abelian T)}
    (hK : spConstructibleTorTowers l E T (q.abelian T) K) :
    spConstructibleTorTowers l E T (q.abelian T) ((towerTwist l E b q t).obj K) :=
  spConstructibleTorTowers_realization_twist l E b q hT t hK

/-- The twisted pullback `f^*(-)(1)[2]` of coefficient towers along `f : X ⟶ Y`, for a twisting
datum `t` on `X`. -/
def twistedPullback (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) {X Y : Scheme.{u}} (f : X ⟶ Y) {c : SpTowerClasses.Chern l E X}
    (t : SpTowerClasses.Twisting l E c) :
    spDerivedCoefficientTowers l E Y (q.abelian Y) ⥤
      spDerivedCoefficientTowers l E X (q.abelian X) :=
  etalePullback l E b o q f ⋙ towerTwist l E b q t ⋙ shiftFunctor _ (2 : ℤ)

/-- If `ℓ` is invertible on `X`, the twisted pullback along `f : X ⟶ Y` preserves constructible
finite-Tor towers. -/
theorem spConstructibleTorTowers_twistedPullback (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hX : IsUnit (l : Γ(X, ⊤))) {c : SpTowerClasses.Chern l E X}
    (t : SpTowerClasses.Twisting l E c) {K : spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (hK : spConstructibleTorTowers l E Y (q.abelian Y) K) :
    spConstructibleTorTowers l E X (q.abelian X) ((twistedPullback l E b o q f t).obj K) :=
  spConstructibleTorTowers_shift l E (q.abelian X)
    (spConstructibleTorTowers_towerTwist l E b q hX t
      (spConstructibleTorTowers_pullback l E b o q f hK)) 2

end AlgebraicGeometry.ProEtale.SpTowerCalculus
