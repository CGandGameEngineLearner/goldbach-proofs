import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_12
import TotientGrid_L3_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi308 : Nat.totient 308 = 120 := step (p := 2) (m := 154) (by decide +kernel) (by decide) phi154 (by decide +kernel)
theorem cell155 : Covered 155 156 := singleton (i := 155) (by rw [show 2*155 = 310 by decide, phi310]; decide +kernel)
theorem cell158 : Covered 158 159 := singleton (i := 158) (by rw [show 2*158 = 316 by decide, phi316]; decide +kernel)
theorem cell159 : Covered 159 160 := singleton (i := 159) (by rw [show 2*159 = 318 by decide, phi318]; decide +kernel)
theorem cell161 : Covered 161 162 := singleton (i := 161) (by rw [show 2*161 = 322 by decide, phi322]; decide +kernel)
theorem phi328 : Nat.totient 328 = 160 := step (p := 2) (m := 164) (by decide +kernel) (by decide) phi164 (by decide +kernel)
theorem phi330 : Nat.totient 330 = 80 := step (p := 2) (m := 165) (by decide +kernel) (by decide) phi165 (by decide +kernel)
theorem cell166 : Covered 166 167 := singleton (i := 166) (by rw [show 2*166 = 332 by decide, phi332]; decide +kernel)
end GoldbachEnergy
