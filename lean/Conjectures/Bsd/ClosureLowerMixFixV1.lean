import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureLowerMixFixV1.FixedRestoration

/-!
# Pack p461: Conjectures.Bsd.ClosureLowerMixFixV1

Minimal pure-signature patch fixing the `Mix.Reaches.map_ker` quantifier bug in
`ClosureExportRadcomMegaC14C15/MixCore.lean:397` (carrier prime 461; 0 hits in mirror `1c6cddd4d`).
-/

theorem Conjectures.Bsd.ClosureLowerMixFixV1 (n : ℕ) : 461 ∣ n ^ 461 - n := by
  have : Fact (Nat.Prime 461) := ⟨by norm_num⟩
  have h : (n : ZMod 461) ^ 461 = (n : ZMod 461) := ZMod.pow_card (n : ZMod 461)
  have h0 : ((n ^ 461 - n : ℕ) : ZMod 461) = 0 := by
    have hle : n ≤ n ^ 461 := Nat.le_self_pow (by norm_num) n
    rw [Nat.cast_sub hle, Nat.cast_pow, h, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 461 - n) 461).mp h0
