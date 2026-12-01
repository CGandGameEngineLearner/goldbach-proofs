import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_16
import TotientGrid_L5_12
import TotientGrid_L5_13
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell220 : Covered 220 221 := singleton (i := 220) (by rw [show 2*220 = 440 by decide, phi440]; decide +kernel)
theorem grid221x223 : Covered 221 223 := pair cell221 cell222
theorem cell225 : Covered 225 226 := singleton (i := 225) (by rw [show 2*225 = 450 by decide, phi450]; decide +kernel)
theorem cell228 : Covered 228 229 := singleton (i := 228) (by rw [show 2*228 = 456 by decide, phi456]; decide +kernel)
theorem grid230x232 : Covered 230 232 := pair cell230 cell231
theorem cell232 : Covered 232 233 := singleton (i := 232) (by rw [show 2*232 = 464 by decide, phi464]; decide +kernel)
theorem cell234 : Covered 234 235 := singleton (i := 234) (by rw [show 2*234 = 468 by decide, phi468]; decide +kernel)
theorem grid235x237 : Covered 235 237 := pair cell235 cell236
end GoldbachEnergy
