import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_13
import TotientGrid_L3_25
import TotientGrid_L3_26
import TotientGrid_L3_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell346 : Covered 346 347 := singleton (i := 346) (by rw [show 2*346 = 692 by decide, phi692]; decide +kernel)
theorem phi351 : Nat.totient 351 = 216 := step (p := 3) (m := 117) (by decide +kernel) (by decide) phi117 (by decide +kernel)
theorem phi708 : Nat.totient 708 = 232 := step (p := 2) (m := 354) (by decide +kernel) (by decide) phi354 (by decide +kernel)
theorem cell355 : Covered 355 356 := singleton (i := 355) (by rw [show 2*355 = 710 by decide, phi710]; decide +kernel)
theorem phi712 : Nat.totient 712 = 352 := step (p := 2) (m := 356) (by decide +kernel) (by decide) phi356 (by decide +kernel)
theorem phi714 : Nat.totient 714 = 192 := step (p := 2) (m := 357) (by decide +kernel) (by decide) phi357 (by decide +kernel)
theorem cell358 : Covered 358 359 := singleton (i := 358) (by rw [show 2*358 = 716 by decide, phi716]; decide +kernel)
theorem cell361 : Covered 361 362 := singleton (i := 361) (by rw [show 2*361 = 722 by decide, phi722]; decide +kernel)
end GoldbachEnergy
