import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_19
import TotientGrid_L3_20
import TotientGrid_L4_19
import TotientGrid_L5_14
import TotientGrid_L5_15
import TotientGrid_L5_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid257x259 : Covered 257 259 := pair cell257 cell258
theorem cell260 : Covered 260 261 := singleton (i := 260) (by rw [show 2*260 = 520 by decide, phi520]; decide +kernel)
theorem grid261x264 : Covered 261 264 := pair cell261 grid262x264
theorem phi528 : Nat.totient 528 = 160 := step (p := 2) (m := 264) (by decide +kernel) (by decide) phi264 (by decide +kernel)
theorem grid266x268 : Covered 266 268 := pair cell266 cell267
theorem grid268x270 : Covered 268 270 := pair cell268 cell269
theorem phi540 : Nat.totient 540 = 144 := step (p := 2) (m := 270) (by decide +kernel) (by decide) phi270 (by decide +kernel)
theorem phi544 : Nat.totient 544 = 256 := step (p := 2) (m := 272) (by decide +kernel) (by decide) phi272 (by decide +kernel)
end GoldbachEnergy
