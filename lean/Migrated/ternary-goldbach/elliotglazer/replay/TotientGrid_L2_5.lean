import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L1_1
import TotientGrid_L1_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi178 : Nat.totient 178 = 88 := step (p := 2) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi91 : Nat.totient 91 = 72 := step (p := 7) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi93 : Nat.totient 93 = 60 := step (p := 3) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi95 : Nat.totient 95 = 72 := step (p := 5) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi194 : Nat.totient 194 = 96 := step (p := 2) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi202 : Nat.totient 202 = 100 := step (p := 2) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi206 : Nat.totient 206 = 102 := step (p := 2) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi214 : Nat.totient 214 = 106 := step (p := 2) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
end GoldbachEnergy
