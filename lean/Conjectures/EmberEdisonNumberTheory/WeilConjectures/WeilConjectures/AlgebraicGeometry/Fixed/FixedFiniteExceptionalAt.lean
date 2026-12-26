/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sf.SfFiniteExceptionalInverseImage
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekLeftAdjoint
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison

/-! # Finite exceptional inverse image in fixed coefficient coordinates

The coefficient universe is that of the module values on the actual small sites.
The right adjoint is determined by its ordinary etale compact-support adjunction.

## Implementation details

* `sfFiniteExceptionalAt` uses the unique-adjoint construction, not an arbitrarily chosen
  pro-etale adjoint, and imposes no boundedness hypothesis.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory

namespace AlgebraicGeometry.ProEtale

/-- The finite-level transported exceptional inverse image at a specified compactification:
R nu_* followed by the ordinary etale right adjoint, followed by exact nu^*.
The fixed-ring module presentation is canonically equivalent to modules over the constant
coefficient sheaf. -/
def sfFiniteExceptionalAt (A : Type (u + 1)) [CommRing A] [Finite A]
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
    [(Etale.rightDerivedLowerShriekOfCompactification
      (ModuleCat.{u + 1} A) c).IsLeftAdjoint] :
    DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} A)) ⥤
      DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} A)) :=
  (comparisonLowerStar (ModuleCat.{u + 1} A) Y).rightDerivedFunctor ⋙
    (Etale.rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} A) c).rightAdjoint ⋙
    (comparisonUpperStar (ModuleCat.{u + 1} A) X).mapDerivedCategory

end AlgebraicGeometry.ProEtale
