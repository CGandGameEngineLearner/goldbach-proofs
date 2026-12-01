import Budget
import LowerRatio_L0_0
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem one {i : ℕ} (h : 99*i < i.totient^2) : Covered i (i+1) := by
  intro j hlo hhi; have e : j=i := by omega
  exact e ▸ h
theorem join {a b c : ℕ} (h : Covered a b) (h' : Covered b c) : Covered a c := by
  intro j hlo hhi; by_cases hj : j < b
  · exact h j hlo hj
  · exact h' j (by omega) hhi
theorem phi7 : Nat.totient 7 = 6 := step (p := 7) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi191 : Nat.totient 191 = 190 := step (p := 191) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1051 : Nat.totient 1051 = 1050 := step (p := 1051) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi701 : Nat.totient 701 = 700 := step (p := 701) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi263 : Nat.totient 263 = 262 := step (p := 263) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi421 : Nat.totient 421 = 420 := step (p := 421) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy