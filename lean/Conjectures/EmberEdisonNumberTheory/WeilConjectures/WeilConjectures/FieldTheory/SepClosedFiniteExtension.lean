/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! # Finite extensions of separably closed fields

A finite extension of a separably closed field is purely inseparable and separably closed.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [IsSepClosed K]

/-- A finite extension `L / K` of a separably closed field `K` is purely inseparable. -/
theorem IsSepClosed.isPurelyInseparable_of_finite [FiniteDimensional K L] :
    IsPurelyInseparable K L :=
  Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed

/-- A finite extension `L` of a separably closed field `K` is separably closed. -/
theorem IsSepClosed.of_finite [FiniteDimensional K L] : IsSepClosed L :=
  Algebra.IsAlgebraic.isSepClosed (F := K)
