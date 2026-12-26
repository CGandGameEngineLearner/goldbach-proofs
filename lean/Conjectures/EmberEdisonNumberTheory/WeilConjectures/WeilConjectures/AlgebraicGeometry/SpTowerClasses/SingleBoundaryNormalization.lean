/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassFinite

/-! # Finite boundary comparison with shared single-complex witnesses
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false

universe u v w
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

/-- Form the finite boundary predicate before specializing the abelian category.
The quotient is placed in degree zero and the root map in degree zero shifted by two.
The two supplied arrows retain exactly the endpoint transports of `finiteBoundaryEquality`. -/
def singleBoundaryEquality {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] {X X' Y Y' : C} (q : X ⟶ X') (r : Y ⟶ Y')
    {A B : Type w} (a : A) (beta : B) : Prop :=
  finiteBoundaryEquality ((DerivedCategory.singleFunctor C 0).map q)
    (((DerivedCategory.singleFunctor C 0).map r)⟦(2 : ℤ)⟧') a beta

end AlgebraicGeometry.ProEtale.SpTowerClasses
