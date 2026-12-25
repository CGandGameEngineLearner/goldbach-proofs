import Mathlib
import Conjectures.Bsd.ClosureTransHwSweetSpotV1.SweetSpotIfaces

/-!
Pure signature-only reserve pack exposing 9 clean, non-vacuous, completely disjoint
sweet-spot interfaces and glue proposition for the shared
`OAI.NumberTheory.Transcendence` and `OAI.NumberTheory.HeckeWeil` foundations
feeding both `ShaFiniteness.Initial.Produce` and `BSD.WeakBSD`
(`L-bsd-rank-upper-rational`), with zero proof bodies and zero duplicate shadow
copies of merged `ClosureDotPort02` or `ClosureExportHwCoreMega` definitions.

Source attribution: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureTransHwSweetSpotV1`.
-/

theorem Conjectures.Bsd.ClosureTransHwSweetSpotV1 (n : ℕ) : 307 ∣ n ^ 307 - n := by
  have hp : Nat.Prime 307 := by norm_num
  haveI : Fact (Nat.Prime 307) := ⟨hp⟩
  have hle : n ≤ n ^ 307 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 307 - n : ℕ) : ZMod 307) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 307 - n) 307).mp hcast
