import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_16
import TotientGrid_L3_17
import TotientGrid_L4_15
import TotientGrid_L5_12
import TotientGrid_L6_4
import TotientGrid_L6_8
import TotientGrid_L6_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid211x214 : Covered 211 214 := pair cell211 grid212x214
theorem phi432 : Nat.totient 432 = 144 := step (p := 2) (m := 216) (by decide +kernel) (by decide) phi216 (by decide +kernel)
theorem grid219x221 : Covered 219 221 := pair cell219 cell220
theorem phi448 : Nat.totient 448 = 192 := step (p := 2) (m := 224) (by decide +kernel) (by decide) phi224 (by decide +kernel)
theorem grid225x228 : Covered 225 228 := pair cell225 grid226x228
theorem grid228x230 : Covered 228 230 := pair cell228 cell229
theorem grid232x234 : Covered 232 234 := pair cell232 cell233
theorem grid234x237 : Covered 234 237 := pair cell234 grid235x237
end GoldbachEnergy
