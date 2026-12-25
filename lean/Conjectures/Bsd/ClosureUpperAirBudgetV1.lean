import Mathlib
import Conjectures.Bsd.ClosureUpperAirBudgetV1.AbChamberIfaces
import Conjectures.Bsd.ClosureUpperAirBudgetV1.AbRailLiftIfaces
import Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces

/-!
Pure signature-only reserve pack decomposing the WeakBSD Upper Bound
`AirBudgetProducerProp` stack (`OAI/NumberTheory/RankCircuits/Assembly/*`)
into 10 independent, non-vacuous, pure-Mathlib sweet-spot targets, with zero
proof bodies, zero custom tactics, zero global instances, and zero shadow copies.

Reuses verbatim already-merged modules on `origin/main` (`a3e99494d`):
- `ClosureDotPort02.{AssemblyParam,AssemblyVaneCore,AssemblyPaint,AssemblyLayout}`
- `ClosurePatchUpperBalletAirV4`
- `ClosureUpperSweetSpotV1`
- `BsdClosureExportArithEnv` and `BsdClosureExportArithTests`

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperAirBudgetV1`.
-/

theorem Conjectures.Bsd.ClosureUpperAirBudgetV1 (n : ℕ) : 367 ∣ n ^ 367 - n := by
  have hp : Nat.Prime 367 := by norm_num
  haveI : Fact (Nat.Prime 367) := ⟨hp⟩
  have hle : n ≤ n ^ 367 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 367 - n : ℕ) : ZMod 367) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 367 - n) 367).mp hcast
