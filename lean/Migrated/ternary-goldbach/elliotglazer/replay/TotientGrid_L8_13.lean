import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_35
import TotientGrid_L4_37
import TotientGrid_L5_29
import TotientGrid_L6_22
import TotientGrid_L6_23
import TotientGrid_L6_24
import TotientGrid_L7_16
import TotientGrid_L7_17
import TotientGrid_L7_18
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid495x497 : Covered 495 497 := pair cell495 cell496
theorem grid500x502 : Covered 500 502 := pair cell500 cell501
theorem cell504 : Covered 504 505 := singleton (i := 504) (by rw [show 2*504 = 1008 by decide, phi1008]; decide +kernel)
theorem grid505x510 : Covered 505 510 := pair grid505x507 grid507x510
theorem grid514x519 : Covered 514 519 := pair grid514x516 grid516x519
theorem grid519x521 : Covered 519 521 := pair cell519 cell520
theorem grid523x528 : Covered 523 528 := pair grid523x525 grid525x528
theorem cell528 : Covered 528 529 := singleton (i := 528) (by rw [show 2*528 = 1056 by decide, phi1056]; decide +kernel)
end GoldbachEnergy
