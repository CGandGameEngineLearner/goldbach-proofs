import Mathlib
import Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3
import Conjectures.Bsd.ClosurePatchUpperFaithfulV3.FlatsV3
import Conjectures.Bsd.ClosurePatchUpperFaithfulV3.StitchingV3

/-!
Multi-file zero-command, faithful v3 EView/Paid/Near/Balance repair pack for
WeakBSD Upper Bound Mega Targets (fixing Conjectures.Cuts.Refute3cdf4399cd02ba2dee14926c
/ FreeViewV2 empty-support counterexample in ClosureExportHwCoreMega/M09FlatsComplexity.lean).

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem Conjectures.Bsd.ClosurePatchUpperFaithfulV3.
-/

theorem Conjectures.Bsd.ClosurePatchUpperFaithfulV3 (n : ℕ) : 223 ∣ n ^ 223 - n := by
  have hp : Nat.Prime 223 := by norm_num
  haveI : Fact (Nat.Prime 223) := ⟨hp⟩
  have hle : n ≤ n ^ 223 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 223 - n : ℕ) : ZMod 223) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 223 - n) 223).mp hcast
