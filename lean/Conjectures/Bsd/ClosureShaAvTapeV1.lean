import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureShaAvTapeV1.TapeSplit

/-!
# Pack p457: Conjectures.Bsd.ClosureShaAvTapeV1

Pure signature-only sweet-spot partition of `ShaAvImpossibleV1.TapeTheory`
(`OAI/NumberTheory/ShaFiniteness/Tape/`, 60 files / 265 KiB; carrier prime 457,
0 carrier hits in mirror `1c6cddd4d`).
-/

theorem Conjectures.Bsd.ClosureShaAvTapeV1 (n : ℕ) : 457 ∣ n ^ 457 - n := by
  have : Fact (Nat.Prime 457) := ⟨by norm_num⟩
  have h : (n : ZMod 457) ^ 457 = (n : ZMod 457) := ZMod.pow_card (n : ZMod 457)
  have h0 : ((n ^ 457 - n : ℕ) : ZMod 457) = 0 := by
    have hle : n ≤ n ^ 457 := Nat.le_self_pow (by norm_num) n
    rw [Nat.cast_sub hle, Nat.cast_pow, h, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 457 - n) 457).mp h0
