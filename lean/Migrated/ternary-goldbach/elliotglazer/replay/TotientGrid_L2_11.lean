import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi422 : Nat.totient 422 = 210 := step (p := 2) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem phi213 : Nat.totient 213 = 140 := step (p := 3) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi215 : Nat.totient 215 = 168 := step (p := 5) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi217 : Nat.totient 217 = 180 := step (p := 7) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi219 : Nat.totient 219 = 144 := step (p := 3) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi221 : Nat.totient 221 = 192 := step (p := 13) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi446 : Nat.totient 446 = 222 := step (p := 2) (m := 223) (by decide +kernel) (by decide) phi223 (by decide +kernel)
theorem phi454 : Nat.totient 454 = 226 := step (p := 2) (m := 227) (by decide +kernel) (by decide) phi227 (by decide +kernel)
end GoldbachEnergy
