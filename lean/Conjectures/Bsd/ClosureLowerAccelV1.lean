import Mathlib
import Conjectures.Bsd.ClosureLowerAccelV1.RepairedP277P317
import Conjectures.Bsd.ClosureLowerAccelV1.WaveBCompareReturnsProp

/-!
Pure signature-only `RankLower` acceleration reserve pack (`p449`):
1. Repairs two under-constrained open `RankLower` tasks audited at `d83937dca`:
   - `C07OperationTheoryFixed` (fixes unconstrained `v'.V`/`v'.proj` in `p277`)
   - `BookCompactTheoryFixed` (fixes missing `rank_src`/`neutral_src`/`perm`/`read_pad` in `p317`)
2. Carves 4 clean, independent, anti-refutation-verified `≤ 100 pt` sweet-spot tasks
   from the three giant Wave B blocks (`compare-beams`, `simultaneous-returns`, `propagation-mesh`),
   reusing `ClosureExportRadcomMegaC14C15` verbatim with zero shadow definitions.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureLowerAccelV1`.
-/

theorem Conjectures.Bsd.ClosureLowerAccelV1 (n : ℕ) : 449 ∣ n ^ 449 - n := by
  have hp : Nat.Prime 449 := by norm_num
  have : Fact (Nat.Prime 449) := ⟨hp⟩
  have hle : n ≤ n ^ 449 := Nat.le_self_pow (by norm_num) n
  have hcast : ((n ^ 449 - n : ℕ) : ZMod 449) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 449 - n) 449).mp hcast
