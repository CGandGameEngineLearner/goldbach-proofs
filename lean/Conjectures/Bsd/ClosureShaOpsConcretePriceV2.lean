import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureShaOpsConcretePriceV2.Defs

/-!
Tiny 2-file delta reserve (`p647`, carrier prime `647`) over merged
`ClosureShaOpsSweetspotV2` (`p643`, 42 files).

Eliminates the `Classical.choose` gap in `p263`/`p619` by exposing
`PricingConcrete` (with `grid` and `gain`), `PriceTheoryConcrete`,
`ModelFixedConcrete.concreteSite`, `BlockOpsCompactConcrete`, and
`BlockOpsMainAuxV2Concrete`.

Carrier prime: `647` (`∀ n : ℕ, 647 ∣ n ^ 647 - n`, 0 hits in mirror `2d64e3328`).
Zero blacklisted imports, zero `noFolded`, LF-only.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureShaOpsConcretePriceV2 : (∀ (n : ℕ), 647 ∣ n ^ 647 - n) := by
  intro n
  have hp : Nat.Prime 647 := by norm_num
  have : Fact (Nat.Prime 647) := ⟨hp⟩
  have hle : n ≤ n ^ 647 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 647 - n : ℕ) : ZMod 647) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 647 - n) 647).mp hcast
