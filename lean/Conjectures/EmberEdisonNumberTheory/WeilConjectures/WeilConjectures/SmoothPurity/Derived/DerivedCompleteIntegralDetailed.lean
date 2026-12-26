/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Derived.DerivedComplete
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicFiniteTorsionConstructibility
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleCohomologicalSupport
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Bounded constructible derived-complete integral coefficients

The derived-complete integral objects whose reductions are finite-torsion constructible in a
common cohomological interval, and the full subcategory `Dᵇ_c(Y, O_E)` they span.

## Implementation details

The reduction at level `n + 1` is `integralDerivedReduction`; the predicate
`intrinsicFiniteTorsionConstructible` expresses bounded constructibility, and
`proEtaleCohomologicalSupport` expresses the support condition.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe d u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme

namespace WeilConjectures

/-- The bounded constructible derived-complete integral objects are the objects whose
reductions are finite-torsion constructible in a common cohomological interval. -/
noncomputable def boundedConstructibleDerivedCompleteIntegral
    (D : FiniteFieldDatum.{d}) (l : ℕ) [Fact l.Prime] (hl : l ≠ D.p)
    (E : Type u) [Field E] [Algebra (Padic l) E]
    [FiniteDimensional (Padic l) E] (Y : AlgebraicGeometry.Scheme.{u}) :
    ObjectProperty (completedIntegralDerivedCategory l E Y D hl) :=
  fun K ↦ IsDerivedComplete l E Y D hl K ∧
    ∃ r s : ℤ, r ≤ s ∧
      ∀ n : ℕ,
        intrinsicFiniteTorsionConstructible l E (n + 1)
          (Nat.succ_le_succ (Nat.zero_le n)) Y
          ((integralDerivedReduction l E Y D hl n).obj K) ∧
          ∀ i : ℤ,
            i ∈ proEtaleCohomologicalSupport
              ((integralDerivedReduction l E Y D hl n).obj K) →
              r ≤ i ∧ i ≤ s

/-- The full subcategory `Dᵇ_c(Y, O_E)` on the derived-complete integral objects with
constructible reductions in one common cohomological interval. Triangulated closure
is a separate theorem and is not assumed in this definition. -/
noncomputable abbrev boundedConstructibleDerivedCompleteIntegralCategory
    (D : FiniteFieldDatum.{d}) (l : ℕ) [Fact l.Prime] (hl : l ≠ D.p)
    (E : Type u) [Field E] [Algebra (Padic l) E]
    [FiniteDimensional (Padic l) E] (Y : AlgebraicGeometry.Scheme.{u}) :=
  (boundedConstructibleDerivedCompleteIntegral D l hl E Y).FullSubcategory

end WeilConjectures
