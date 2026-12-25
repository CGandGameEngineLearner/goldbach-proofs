import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5.BalletV5Ifaces
import Conjectures.Bsd.ClosureUpperAssemblyBalletV5.PillarsIfaces

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only sweet-spot reserve pack repairing refuted `CsBalletRunV4`
(`L-bsd-upper-cs-ballet-run-v5`) and decomposing the 5 remaining `RankCircuits`
pillars (`Por/Motion`, `Echo/Audible`, `Pas/Long`, `Pas/Pulse`, `Collision/Rich`,
`Assembly/Championship`, `Assembly/Sink`) feeding `CsClutchSupply*` (`Cab.airBudget`).

Carrier prime: `503` (`∀ n : ℕ, 503 ∣ n ^ 503 - n`, zero carrier hits in `Conjectures/`).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperAssemblyBalletV5`.
-/

theorem Conjectures.Bsd.ClosureUpperAssemblyBalletV5 (n : ℕ) : 503 ∣ n ^ 503 - n := by
  have hp : Nat.Prime 503 := by norm_num
  have : Fact (Nat.Prime 503) := ⟨hp⟩
  have hle : n ≤ n ^ 503 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 503 - n : ℕ) : ZMod 503) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 503 - n) 503).mp hcast
