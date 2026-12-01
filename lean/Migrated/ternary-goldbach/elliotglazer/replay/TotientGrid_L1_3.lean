import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi83 : Nat.totient 83 = 82 := step (p := 83) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi89 : Nat.totient 89 = 88 := step (p := 89) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi97 : Nat.totient 97 = 96 := step (p := 97) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi101 : Nat.totient 101 = 100 := step (p := 101) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi103 : Nat.totient 103 = 102 := step (p := 103) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi107 : Nat.totient 107 = 106 := step (p := 107) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi109 : Nat.totient 109 = 108 := step (p := 109) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi113 : Nat.totient 113 = 112 := step (p := 113) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
