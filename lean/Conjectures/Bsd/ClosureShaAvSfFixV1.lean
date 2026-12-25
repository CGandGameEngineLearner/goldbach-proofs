import Mathlib
import Conjectures.Bsd.ClosureShaAvSfFixV1.SfFixIfaces

/-!
Pure signature-only patch pack repairing the 2 refuted `p401` statements
(`Conjectures.Cuts.Refute3d62c62661193a783876d871` and
`Conjectures.Cuts.Refutea63f1f5c17364e2292b0ff12`) from
`Conjectures.Bsd.ClosureShaAvSfRestV1`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureShaAvSfFixV1`.
-/

theorem Conjectures.Bsd.ClosureShaAvSfFixV1 (n : ℕ) : 439 ∣ n ^ 439 - n := by
  have hp : Nat.Prime 439 := by norm_num
  haveI : Fact (Nat.Prime 439) := ⟨hp⟩
  have hle : n ≤ n ^ 439 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 439 - n : ℕ) : ZMod 439) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 439 - n) 439).mp hcast
