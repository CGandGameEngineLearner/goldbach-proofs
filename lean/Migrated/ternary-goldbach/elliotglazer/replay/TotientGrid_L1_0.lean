import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem singleton {i : Nat} (h : ok (2*i) (2*i).totient = true) : Covered i (i+1) := by
  intro m h1 h2; have : m = i := by omega
  exact this ▸ h
theorem pair {l m r : Nat} (a : Covered l m) (b : Covered m r) : Covered l r := by
  intro j hj hk; by_cases h : j < m
  · exact a j hj h
  · exact b j (by omega) hk
theorem phi2 : Nat.totient 2 = 1 := step (p := 2) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi3 : Nat.totient 3 = 2 := step (p := 3) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi5 : Nat.totient 5 = 4 := step (p := 5) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi7 : Nat.totient 7 = 6 := step (p := 7) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi11 : Nat.totient 11 = 10 := step (p := 11) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi13 : Nat.totient 13 = 12 := step (p := 13) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
