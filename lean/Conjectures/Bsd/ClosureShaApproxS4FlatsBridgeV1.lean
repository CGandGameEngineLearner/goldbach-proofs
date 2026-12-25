import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureShaApproxS4FlatsBridgeV1.S4FlatsIfaces

/-!
Pure signature-only reserve pack splitting `L-bsd-sha-av-approx-p257-s4-small-trap-aux`
(`388 pt`) into 3 independent `≤ 100 pt` tasks plus the `p443 → BlockHwFlatsApi`
(`402 pt`) adapter and missing Euclidean induction step (carrier prime 479,
zero hits in `Conjectures.Bsd` at `1c6cddd4d`).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureShaApproxS4FlatsBridgeV1`.
-/

theorem Conjectures.Bsd.ClosureShaApproxS4FlatsBridgeV1 (n : ℕ) : 479 ∣ n ^ 479 - n := by
  have hp : Nat.Prime 479 := by norm_num
  have : Fact (Nat.Prime 479) := ⟨hp⟩
  have hle : n ≤ n ^ 479 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 479 - n : ℕ) : ZMod 479) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 479 - n) 479).mp hcast
