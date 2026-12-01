import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_15
import TotientGrid_L5_10
import TotientGrid_L5_11
import TotientGrid_L5_12
import TotientGrid_L5_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell189 : Covered 189 190 := singleton (i := 189) (by rw [show 2*189 = 378 by decide, phi378]; decide +kernel)
theorem cell196 : Covered 196 197 := singleton (i := 196) (by rw [show 2*196 = 392 by decide, phi392]; decide +kernel)
theorem cell198 : Covered 198 199 := singleton (i := 198) (by rw [show 2*198 = 396 by decide, phi396]; decide +kernel)
theorem phi400 : Nat.totient 400 = 160 := step (p := 2) (m := 200) (by decide +kernel) (by decide) phi200 (by decide +kernel)
theorem cell204 : Covered 204 205 := singleton (i := 204) (by rw [show 2*204 = 408 by decide, phi408]; decide +kernel)
theorem phi416 : Nat.totient 416 = 192 := step (p := 2) (m := 208) (by decide +kernel) (by decide) phi208 (by decide +kernel)
theorem cell210 : Covered 210 211 := singleton (i := 210) (by rw [show 2*210 = 420 by decide, phi420]; decide +kernel)
theorem grid212x214 : Covered 212 214 := pair cell212 cell213
end GoldbachEnergy
