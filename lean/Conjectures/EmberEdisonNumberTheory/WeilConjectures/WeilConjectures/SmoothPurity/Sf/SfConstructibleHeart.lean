/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Supporting.ConstructibleHeart
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.GeneralAlgebraicallyClosedCoefficients.GeneralAlgebraicallyClosedCoefficients
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Sf.SfIntegralStandardTruncations
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.DeligneLaumon.SfScalarExtensionComposition
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Triangulated.TStructure.Heart

/-! # Constructible hearts on the intrinsic coefficient categories

The standard cohomological classes on the intrinsic integral and rational constructible
categories, from which the constructible heart and its standard t-structure are built.

## Main definitions

- `sfIntegralStandardClass`: the integral standard class, with either cohomological inequality.
- `sfRationalStandardClass`: its isomorphism closure in the rational category.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (Y : Scheme.{u})

/-- The integral standard class, with either cohomological inequality. -/
def sfIntegralStandardClass (nonpositive : Bool) (n : ℤ) :
    ObjectProperty (sfIntegralConstructibleCategory l E Y) :=
  fun K ↦ ∀ i : ℤ, (if nonpositive then n < i else i < n) →
    IsZero ((DerivedCategory.homologyFunctor (scalarReductionSource l E Y) i).obj K.obj)

/-- Rational standard classes are the isomorphism closures of the integral classes. -/
def sfRationalStandardClass (nonpositive : Bool) (n : ℤ) :
    ObjectProperty (sfRationalConstructibleCategory l E Y) :=
  fun K ↦ ∃ M : sfIntegralConstructibleCategory l E Y,
    sfIntegralStandardClass l E Y nonpositive n M ∧
      Nonempty (K ≅ (sfRationalConstructibleLocalization l E Y).obj M)

variable (Ω : Type v) [Field Ω] [Algebra (Padic l) Ω] [IsAlgClosure (Padic l) Ω]

variable (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
  [base : Y.Over (Spec (.of D.k))]
  [hft : LocallyOfFiniteType (Y ↘ Spec (.of D.k))]
  [hqc : QuasiCompact (Y ↘ Spec (.of D.k))]

include D hl base hft hqc

end WeilConjectures
