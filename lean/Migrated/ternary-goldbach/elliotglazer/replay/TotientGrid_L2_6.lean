import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L1_1
import TotientGrid_L1_3
import TotientGrid_L1_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi218 : Nat.totient 218 = 108 := step (p := 2) (m := 109) (by decide +kernel) (by decide) phi109 (by decide +kernel)
theorem phi111 : Nat.totient 111 = 72 := step (p := 3) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi226 : Nat.totient 226 = 112 := step (p := 2) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem phi115 : Nat.totient 115 = 88 := step (p := 5) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi119 : Nat.totient 119 = 96 := step (p := 7) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi121 : Nat.totient 121 = 110 := step (p := 11) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi123 : Nat.totient 123 = 80 := step (p := 3) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi254 : Nat.totient 254 = 126 := step (p := 2) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
end GoldbachEnergy
