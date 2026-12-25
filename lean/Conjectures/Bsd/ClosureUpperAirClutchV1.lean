import Mathlib
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcBoxOfficeIfaces
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcBankTourIfaces
import Conjectures.Bsd.ClosureUpperAirClutchV1.AcStadiumClutchIfaces

/-!
Pure signature-only reserve pack completing the `RankUpper` decomposition chain:
`p367` (`ClosureUpperAirBudgetV1` + all 10 merged `UpperAb*`) + `p379`
(`ClosureUpperAirSqvfV1`) + `p421` (`ClosureUpperAirClutchV1`) →
`∀ e : SeedEc.Env, AirClutchFamily e` → `AirBudgetProducerProp` → `Frozen.RankUpperRational`.

Covers `OAI/NumberTheory/RankCircuits/Assembly/{BoxOffice,Tow,Bank,Tour,Championship,Fairway,Stadium,Airport,Clutch,Sink}.lean`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Exports only the single carrier theorem `Conjectures.Bsd.ClosureUpperAirClutchV1`.
-/

theorem Conjectures.Bsd.ClosureUpperAirClutchV1 (n : ℕ) : 421 ∣ n ^ 421 - n := by
  have hp : Nat.Prime 421 := by norm_num
  have : Fact (Nat.Prime 421) := ⟨hp⟩
  have hle : n ≤ n ^ 421 := Nat.le_self_pow (by decide) n
  have hcast : ((n ^ 421 - n : ℕ) : ZMod 421) = 0 := by
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
  exact (ZMod.natCast_eq_zero_iff (n ^ 421 - n) 421).mp hcast
