import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_19
import TotientGrid_L4_18
import TotientGrid_L4_19
import TotientGrid_L4_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi520 : Nat.totient 520 = 192 := step (p := 2) (m := 260) (by decide +kernel) (by decide) phi260 (by decide +kernel)
theorem cell261 : Covered 261 262 := singleton (i := 261) (by rw [show 2*261 = 522 by decide, phi522]; decide +kernel)
theorem grid262x264 : Covered 262 264 := pair cell262 cell263
theorem cell266 : Covered 266 267 := singleton (i := 266) (by rw [show 2*266 = 532 by decide, phi532]; decide +kernel)
theorem cell268 : Covered 268 269 := singleton (i := 268) (by rw [show 2*268 = 536 by decide, phi536]; decide +kernel)
theorem cell273 : Covered 273 274 := singleton (i := 273) (by rw [show 2*273 = 546 by decide, phi546]; decide +kernel)
theorem cell275 : Covered 275 276 := singleton (i := 275) (by rw [show 2*275 = 550 by decide, phi550]; decide +kernel)
theorem phi552 : Nat.totient 552 = 176 := step (p := 2) (m := 276) (by decide +kernel) (by decide) phi276 (by decide +kernel)
end GoldbachEnergy
