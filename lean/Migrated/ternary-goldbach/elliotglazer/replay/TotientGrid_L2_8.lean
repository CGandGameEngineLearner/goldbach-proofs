import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_4
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi298 : Nat.totient 298 = 148 := step (p := 2) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem phi302 : Nat.totient 302 = 150 := step (p := 2) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi155 : Nat.totient 155 = 120 := step (p := 5) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi314 : Nat.totient 314 = 156 := step (p := 2) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi159 : Nat.totient 159 = 104 := step (p := 3) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi161 : Nat.totient 161 = 132 := step (p := 7) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi326 : Nat.totient 326 = 162 := step (p := 2) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi334 : Nat.totient 334 = 166 := step (p := 2) (m := 167) (by decide +kernel) (by decide) phi167 (by decide +kernel)
end GoldbachEnergy
