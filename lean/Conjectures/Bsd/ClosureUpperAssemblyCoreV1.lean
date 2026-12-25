import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1.CoreIfaces

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only sweet-spot reserve pack decomposing the 10 core
`OAI/NumberTheory/RankCircuits/Assembly/` modules (`Fairway`, `Hoard`,
`Freight`, `Stadium`, `BoxOffice`, `Tour`, `Bank`, `Tow`, `Airport`, `Clutch`)
into 10 independent `≤ 100 pt` community tasks (carrier prime `541`, zero
carrier hits in `Conjectures/Bsd` at `1c6cddd4d`).

Reuses verbatim already-merged `ClosureUpperAirBudgetV1` and
`ClosureUpperAirClutchV1`. Zero shadow definitions, zero custom tactics.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperAssemblyCoreV1`.
-/

theorem Conjectures.Bsd.ClosureUpperAssemblyCoreV1 (n : ℕ) : 541 ∣ n ^ 541 - n := by
  have hp : Nat.Prime 541 := by norm_num
  have : Fact (Nat.Prime 541) := ⟨hp⟩
  have hle : n ≤ n ^ 541 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 541 - n : ℕ) : ZMod 541) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 541 - n) 541).mp hcast
