import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureUpperClutchSinkV1.CsSinkIfaces

/-!
Pure signature-only sweet-spot reserve pack directly decomposing the missing
Track-A realization layer feeding `Conjectures.Bsd.UpperAirClutchV1.StadiumSink.ClutchGameSupply`
(carrier prime 463).

Zero theorems beyond the single carrier, zero shadow definitions, zero custom
tactics, zero proof bodies in interface files, LF-only.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperClutchSinkV1`.
-/

theorem Conjectures.Bsd.ClosureUpperClutchSinkV1 (n : ℕ) : 463 ∣ n ^ 463 - n := by
  have hp : Nat.Prime 463 := by norm_num
  have : Fact (Nat.Prime 463) := ⟨hp⟩
  have hle : n ≤ n ^ 463 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 463 - n : ℕ) : ZMod 463) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 463 - n) 463).mp hcast
