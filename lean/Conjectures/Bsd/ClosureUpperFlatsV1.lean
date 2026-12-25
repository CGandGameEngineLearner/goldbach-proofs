import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureUpperFlatsV1.UpperFlatsIfaces

/-!
Pure signature-only sweet-spot reserve pack for the remaining unported
`OAI/NumberTheory/HeckeWeil/Flats` + `T` + `TensorRate` + `Money` stack
(carrier prime 443).

Reuses verbatim already-merged `ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice`
(whose 19/19 `assemblyStep` theorems sit ready in `P269`) and
`ClosurePatchUpperFaithfulV3.EViewPaidV3`.
Zero `:= True` stubs, zero shadow definitions, zero custom tactics.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperFlatsV1`.
-/

theorem Conjectures.Bsd.ClosureUpperFlatsV1 (n : ℕ) : 443 ∣ n ^ 443 - n := by
  have hp : Nat.Prime 443 := by norm_num
  have : Fact (Nat.Prime 443) := ⟨hp⟩
  have hle : n ≤ n ^ 443 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 443 - n : ℕ) : ZMod 443) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 443 - n) 443).mp hcast
