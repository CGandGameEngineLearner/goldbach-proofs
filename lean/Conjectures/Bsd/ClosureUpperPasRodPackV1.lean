import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureUpperPasRodPackV1.RodPackIfaces

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only sweet-spot reserve pack decomposing the remaining unported
`OAI/NumberTheory/RankCircuits/Pas/{Pack, Remote, Rod, Span}/` modules
(carrier prime `571`, zero carrier hits in `Conjectures/Bsd` at `1c6cddd4d`,
zero overlap with `p521`, `p557`, `p563`, and `p547`).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperPasRodPackV1`.
-/

theorem Conjectures.Bsd.ClosureUpperPasRodPackV1 (n : ℕ) : 571 ∣ n ^ 571 - n := by
  have hp : Nat.Prime 571 := by norm_num
  have : Fact (Nat.Prime 571) := ⟨hp⟩
  have hle : n ≤ n ^ 571 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 571 - n : ℕ) : ZMod 571) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 571 - n) 571).mp hcast
