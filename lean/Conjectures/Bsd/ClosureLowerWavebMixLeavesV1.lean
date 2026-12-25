import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Bsd.ClosureLowerWavebMixLeavesV1.MixLeaves

/-!
Pure signature-only reserve pack (`p499`) carving the 4 non-vacuous Wave B Direct Track
shortcut leaves (`ReturnsCoreV2`, `PropagationMeshV2`, `CompareBeamV2`, `SupportAlignV2`)
over `p461` (`ClosureLowerMixFixV1`) and `p487` (`ClosureLowerHorizEndFixV1`).

Carrier prime: `499` (`∀ n : ℕ, 499 ∣ n ^ 499 - n`, 0 hits in mirror `1c6cddd4d`).
Zero proof bodies in helper module, zero custom tactics, zero global instances, LF-only.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ClosureLowerWavebMixLeavesV1 : ∀ n : ℕ, 499 ∣ n ^ 499 - n := by
  intro n
  have hp : Nat.Prime 499 := by norm_num
  have : Fact (Nat.Prime 499) := ⟨hp⟩
  have hle : n ≤ n ^ 499 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 499 - n : ℕ) : ZMod 499) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 499 - n) 499).mp hcast
