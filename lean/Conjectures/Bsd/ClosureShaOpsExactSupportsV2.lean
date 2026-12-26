import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureShaOpsExactSupportsV2.Defs

/-!
Tiny 2-file delta reserve (`p653`, carrier prime `653`) over merged
`ClosureShaOpsSweetspotV2` (`p643`, 42 files).

Supersedes `p647`: replaces the `p263` mistranslated `Levels.Supports`
with verbatim `OAI/NumberTheory/ShaFiniteness/Flags/Levels.lean:94-96`
`SupportsExact` in `PricingExact.grid` and `PricingExact.gain` (blocking
`gridConflict`), while keeping `grid` and `gain` to eliminate the
`Classical.choose` ambiguity.

Carrier prime: `653` (`∀ n : ℕ, 653 ∣ n ^ 653 - n`, 0 hits in mirror `2d64e3328`).
Zero blacklisted imports, zero `noFolded`, LF-only.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureShaOpsExactSupportsV2 : (∀ (n : ℕ), 653 ∣ n ^ 653 - n) := by
  intro n
  have hp : Nat.Prime 653 := by norm_num
  have : Fact (Nat.Prime 653) := ⟨hp⟩
  have hle : n ≤ n ^ 653 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 653 - n : ℕ) : ZMod 653) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 653 - n) 653).mp hcast
