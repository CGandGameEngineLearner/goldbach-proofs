/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.GRing
public import Mathlib.RingTheory.FiniteType
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.FiniteTypeGRing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.IntGRing

/-!
# Finitely generated integer algebras are G-rings

Every finite type `ℤ`-algebra is a G-ring, since `ℤ` is a G-ring and G-rings are stable under
finite type extensions.

## References

* [Stacks, Tag 07PX]
* [Stacks, Tag 07PV]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

/-- Every finitely generated commutative ring, regarded as an algebra over the integers,
is a G-ring. -/
theorem isGRing_of_finiteType_int (R : Type u) [CommRing R] [Algebra.FiniteType ℤ R] :
    IsGRing R := by
  exact isGRing_of_finiteType (R := ℤ) (S := R) Int.isGRing
