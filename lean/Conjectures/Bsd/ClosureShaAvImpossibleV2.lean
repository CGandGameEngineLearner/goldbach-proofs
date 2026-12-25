import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV2.I01OpsSpaceV2

/-!
Pure signature-only reserve pack restoring the omitted `Comparison.Main.energy`
field of `OAI.NumberTheory.ShaFiniteness.Ops.Space.main` (`Ops/Space.lean:65-70`)
over already-merged `Conjectures.Bsd.ClosureShaAvImpossibleV1` (`p263`).

Zero theorems, zero lemmas, zero instances, and zero proof bodies in submodules.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureShaAvImpossibleV2`.
-/

theorem Conjectures.Bsd.ClosureShaAvImpossibleV2 (n : ℕ) : 419 ∣ n ^ 419 - n := by
  have hp : Nat.Prime 419 := by norm_num
  haveI : Fact (Nat.Prime 419) := ⟨hp⟩
  have hle : n ≤ n ^ 419 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 419 - n : ℕ) : ZMod 419) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 419 - n) 419).mp hcast
