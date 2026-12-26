/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Intrinsic.ProEtaleIntrinsicExtensionByZeroExact
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantDerivedDirectImage
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Sf.SfDerivedDirectImage
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionFinite
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionSupplement
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.Refinement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.RefinementCategory
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Ambient exceptional right adjoint datum


The canonical compact-support candidate uses the ordinary unbounded derived category of
modules over the constant coefficient sheaf. No compactification-independence theorem or
preservation theorem is used: the right adjoints and their coherent comparison maps are
data, and the predicate asks whether such data exist.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

/-- The finite-level compact-support candidate for a specified compactification: the
termwise descent of extension by zero followed by the ordinary K-injective right derived
direct image. -/
noncomputable def sfAmbientCompactSupportCandidate
    (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} {f : X ⟶ Y}
    (d : Compactification f) : proEtaleDerivedCategory X A ⥤ proEtaleDerivedCategory Y A :=
  (sfIntrinsicExtensionByZero d.i A).mapDerivedCategory ⋙
    proEtaleConstantDerivedDirectImage d.g A

end AlgebraicGeometry.Scheme
