import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_37
import TotientGrid_L4_36
import TotientGrid_L5_28
import TotientGrid_L5_30
import TotientGrid_L6_10
import TotientGrid_L6_22
import TotientGrid_L6_23
import TotientGrid_L6_24
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell500 : Covered 500 501 := singleton (i := 500) (by rw [show 2*500 = 1000 by decide, phi1000]; decide +kernel)
theorem phi1008 : Nat.totient 1008 = 288 := step (p := 2) (m := 504) (by decide +kernel) (by decide) phi504 (by decide +kernel)
theorem grid507x510 : Covered 507 510 := pair cell507 grid508x510
theorem grid510x512 : Covered 510 512 := pair cell510 cell511
theorem grid516x519 : Covered 516 519 := pair cell516 grid517x519
theorem cell520 : Covered 520 521 := singleton (i := 520) (by rw [show 2*520 = 1040 by decide, phi1040]; decide +kernel)
theorem grid521x523 : Covered 521 523 := pair cell521 cell522
theorem grid525x528 : Covered 525 528 := pair cell525 grid526x528
end GoldbachEnergy
