import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_43
import TotientGrid_L4_42
import TotientGrid_L4_44
import TotientGrid_L5_17
import TotientGrid_L5_33
import TotientGrid_L5_34
import TotientGrid_L5_35
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid590x592 : Covered 590 592 := pair cell590 cell591
theorem phi1184 : Nat.totient 1184 = 576 := step (p := 2) (m := 592) (by decide +kernel) (by decide) phi592 (by decide +kernel)
theorem phi1188 : Nat.totient 1188 = 360 := step (p := 2) (m := 594) (by decide +kernel) (by decide) phi594 (by decide +kernel)
theorem grid596x598 : Covered 596 598 := pair cell596 cell597
theorem grid601x603 : Covered 601 603 := pair cell601 cell602
theorem grid603x605 : Covered 603 605 := pair cell603 cell604
theorem grid605x607 : Covered 605 607 := pair cell605 cell606
theorem grid610x612 : Covered 610 612 := pair cell610 cell611
end GoldbachEnergy
