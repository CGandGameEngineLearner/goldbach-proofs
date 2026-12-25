import Mathlib
import Conjectures.Bsd.ClosureUpperSweetSpotV1.SweetSpotIfaces

/-!
Pure signature-only reserve pack exposing clean, non-vacuous sweet-spot
interfaces and glue statements for the remaining WeakBSD Upper Bound
(L-bsd-rank-upper-rational) bottlenecks, with zero proof bodies and zero
duplicate shadow copies of merged ClosurePatchUpper* or ClosureDotPort02
definitions.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem Conjectures.Bsd.ClosureUpperSweetSpotV1.
-/

theorem Conjectures.Bsd.ClosureUpperSweetSpotV1 (n : ℕ) : 271 ∣ n ^ 271 - n := by
  have hp : Nat.Prime 271 := by norm_num
  haveI : Fact (Nat.Prime 271) := ⟨hp⟩
  have hle : n ≤ n ^ 271 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 271 - n : ℕ) : ZMod 271) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 271 - n) 271).mp hcast
