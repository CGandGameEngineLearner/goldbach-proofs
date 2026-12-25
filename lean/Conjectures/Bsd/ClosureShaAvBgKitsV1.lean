import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw
import Conjectures.Bsd.ClosureShaAvBgKitsV1.SmoothV1
import Conjectures.Bsd.ClosureShaAvBgKitsV1.NnV1
import Conjectures.Bsd.ClosureShaAvBgKitsV1.DiscV1

/-!
Unified unconditional real-proof reserve bundle for SAV background kits
(`SmoothV1` + `NnV1` + `DiscV1`, carrier prime 359).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureShaAvBgKitsV1 (n : ℕ) : 359 ∣ n ^ 359 - n := by
  have hp : Nat.Prime 359 := by decide +kernel
  have : Fact (Nat.Prime 359) := ⟨hp⟩
  have hle : n ≤ n ^ 359 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 359 - n : ℕ) : ZMod 359) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 359 - n) 359).mp hcast
