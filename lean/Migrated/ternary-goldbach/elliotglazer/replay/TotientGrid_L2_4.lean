import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi69 : Nat.totient 69 = 44 := step (p := 3) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi142 : Nat.totient 142 = 70 := step (p := 2) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi146 : Nat.totient 146 = 72 := step (p := 2) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi77 : Nat.totient 77 = 60 := step (p := 7) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi158 : Nat.totient 158 = 78 := step (p := 2) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi166 : Nat.totient 166 = 82 := step (p := 2) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi85 : Nat.totient 85 = 64 := step (p := 5) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi87 : Nat.totient 87 = 56 := step (p := 3) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
end GoldbachEnergy
