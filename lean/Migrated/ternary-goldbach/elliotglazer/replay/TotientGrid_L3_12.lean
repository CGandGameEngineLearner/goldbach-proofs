import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_3
import TotientGrid_L2_4
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi310 : Nat.totient 310 = 120 := step (p := 2) (m := 155) (by decide +kernel) (by decide) phi155 (by decide +kernel)
theorem cell157 : Covered 157 158 := singleton (i := 157) (by rw [show 2*157 = 314 by decide, phi314]; decide +kernel)
theorem phi316 : Nat.totient 316 = 156 := step (p := 2) (m := 158) (by decide +kernel) (by decide) phi158 (by decide +kernel)
theorem phi318 : Nat.totient 318 = 104 := step (p := 2) (m := 159) (by decide +kernel) (by decide) phi159 (by decide +kernel)
theorem phi322 : Nat.totient 322 = 132 := step (p := 2) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem cell163 : Covered 163 164 := singleton (i := 163) (by rw [show 2*163 = 326 by decide, phi326]; decide +kernel)
theorem phi165 : Nat.totient 165 = 80 := step (p := 3) (m := 55) (by decide +kernel) (by decide) phi55 (by decide +kernel)
theorem phi332 : Nat.totient 332 = 164 := step (p := 2) (m := 166) (by decide +kernel) (by decide) phi166 (by decide +kernel)
end GoldbachEnergy
