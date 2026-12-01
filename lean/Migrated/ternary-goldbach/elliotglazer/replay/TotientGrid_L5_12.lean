import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_17
import TotientGrid_L4_15
import TotientGrid_L4_16
import TotientGrid_L4_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell212 : Covered 212 213 := singleton (i := 212) (by rw [show 2*212 = 424 by decide, phi424]; decide +kernel)
theorem grid214x216 : Covered 214 216 := pair cell214 cell215
theorem grid217x219 : Covered 217 219 := pair cell217 cell218
theorem phi440 : Nat.totient 440 = 160 := step (p := 2) (m := 220) (by decide +kernel) (by decide) phi220 (by decide +kernel)
theorem cell222 : Covered 222 223 := singleton (i := 222) (by rw [show 2*222 = 444 by decide, phi444]; decide +kernel)
theorem phi450 : Nat.totient 450 = 120 := step (p := 2) (m := 225) (by decide +kernel) (by decide) phi225 (by decide +kernel)
theorem grid226x228 : Covered 226 228 := pair cell226 cell227
theorem phi456 : Nat.totient 456 = 144 := step (p := 2) (m := 228) (by decide +kernel) (by decide) phi228 (by decide +kernel)
end GoldbachEnergy
