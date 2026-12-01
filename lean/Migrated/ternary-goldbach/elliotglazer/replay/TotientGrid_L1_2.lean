import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi47 : Nat.totient 47 = 46 := step (p := 47) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi53 : Nat.totient 53 = 52 := step (p := 53) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi59 : Nat.totient 59 = 58 := step (p := 59) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi61 : Nat.totient 61 = 60 := step (p := 61) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi67 : Nat.totient 67 = 66 := step (p := 67) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi71 : Nat.totient 71 = 70 := step (p := 71) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi73 : Nat.totient 73 = 72 := step (p := 73) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi79 : Nat.totient 79 = 78 := step (p := 79) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
