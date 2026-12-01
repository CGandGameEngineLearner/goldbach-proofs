import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_36
import TotientGrid_L4_36
import TotientGrid_L4_37
import TotientGrid_L5_15
import TotientGrid_L5_28
import TotientGrid_L5_29
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid505x507 : Covered 505 507 := pair cell505 cell506
theorem grid508x510 : Covered 508 510 := pair cell508 cell509
theorem cell510 : Covered 510 511 := singleton (i := 510) (by rw [show 2*510 = 1020 by decide, phi1020]; decide +kernel)
theorem cell513 : Covered 513 514 := singleton (i := 513) (by rw [show 2*513 = 1026 by decide, phi1026]; decide +kernel)
theorem cell516 : Covered 516 517 := singleton (i := 516) (by rw [show 2*516 = 1032 by decide, phi1032]; decide +kernel)
theorem grid517x519 : Covered 517 519 := pair cell517 cell518
theorem phi1040 : Nat.totient 1040 = 384 := step (p := 2) (m := 520) (by decide +kernel) (by decide) phi520 (by decide +kernel)
theorem cell522 : Covered 522 523 := singleton (i := 522) (by rw [show 2*522 = 1044 by decide, phi1044]; decide +kernel)
end GoldbachEnergy
