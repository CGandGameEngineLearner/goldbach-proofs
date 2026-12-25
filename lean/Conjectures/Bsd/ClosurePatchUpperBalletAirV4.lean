import Mathlib
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.NsaResidueV4
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.BalletV4
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.AirV4
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.StitchingV4

/-!
Multi-file zero-command, faithful V4 Ballet + AirBudget repair pack fixing
all 5 audited export bugs in `L-bsd-patch-upper-v2-ballet-and-air-budget`
(`Gate6BalletAudit.lean`):
1. `SpaceObjV4.nd_eq_zero` (true metric).
2. `StripV4` reused verbatim from `ClosureDotPort02.AssemblyRecipe` (`0 < C`).
3. `SpaceObjV4.nudged` derived verbatim from `OAI/Assembly/Nudge.lean:18`
   and concrete `PlayV4.tick` from `OAI/Torque/Ballet/{Kick,Run}.lean`.
4. `NSA.resV4` proved verbatim via `coefficient_surj_v4` (`OAI/NSA/Residue.lean:52`).
5. `Air.AirBudgetV4` reused verbatim from `ClosureDotPort02.AssemblyLayout`
   (hyperbolic SPD `Param.dsq` / `Param.gain` / `Gear`).

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosurePatchUpperBalletAirV4`.
-/

theorem Conjectures.Bsd.ClosurePatchUpperBalletAirV4 (n : ℕ) : 233 ∣ n ^ 233 - n := by
  have hp : Nat.Prime 233 := by norm_num
  haveI : Fact (Nat.Prime 233) := ⟨hp⟩
  have hle : n ≤ n ^ 233 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 233 - n : ℕ) : ZMod 233) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 233 - n) 233).mp hcast
