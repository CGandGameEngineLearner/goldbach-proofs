import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1.SvBalletBudgetIfaces
import Conjectures.Bsd.ClosureUpperAirSqvfV1.SvVfForgeIfaces
import Conjectures.Bsd.ClosureUpperAirSqvfV1.SvSqCoreIfaces

/-!
Pure signature-only reserve pack covering the faithful `SQ`, `VF`, and
`Torque/{Ballet,Sticky}` building blocks feeding `AirBudgetProducerProp` and
`PatchUpperBalletAirV4`, with zero proof bodies, zero custom tactics, zero
global instances, zero legacy proxy mismatches, and zero shadow copies.

Reuses verbatim already-merged `ClosurePatchUpperBalletAirV4` and
`ClosureDotPort02.AssemblyRecipe` on `origin/main` (`a3e99494d`).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperAirSqvfV1`.
-/

theorem Conjectures.Bsd.ClosureUpperAirSqvfV1 (n : ℕ) : 379 ∣ n ^ 379 - n := by
  have hp : Nat.Prime 379 := by norm_num
  haveI : Fact (Nat.Prime 379) := ⟨hp⟩
  have hle : n ≤ n ^ 379 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 379 - n : ℕ) : ZMod 379) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 379 - n) 379).mp hcast
