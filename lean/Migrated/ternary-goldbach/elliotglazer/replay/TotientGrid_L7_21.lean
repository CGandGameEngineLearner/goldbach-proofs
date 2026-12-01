import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_44
import TotientGrid_L4_44
import TotientGrid_L4_45
import TotientGrid_L6_13
import TotientGrid_L6_28
import TotientGrid_L6_29
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell612 : Covered 612 613 := singleton (i := 612) (by rw [show 2*612 = 1224 by decide, phi1224]; decide +kernel)
theorem cell616 : Covered 616 617 := singleton (i := 616) (by rw [show 2*616 = 1232 by decide, phi1232]; decide +kernel)
theorem grid619x621 : Covered 619 621 := pair cell619 cell620
theorem grid621x623 : Covered 621 623 := pair cell621 cell622
theorem phi1248 : Nat.totient 1248 = 384 := step (p := 2) (m := 624) (by decide +kernel) (by decide) phi624 (by decide +kernel)
theorem grid625x628 : Covered 625 628 := pair cell625 grid626x628
theorem cell630 : Covered 630 631 := singleton (i := 630) (by rw [show 2*630 = 1260 by decide, phi1260]; decide +kernel)
theorem grid632x634 : Covered 632 634 := pair cell632 cell633
end GoldbachEnergy
