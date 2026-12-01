import Totient
import TotientGrid_L0_0
import TotientGrid_L10_7
import TotientGrid_L10_8
import TotientGrid_L11_4
import TotientGrid_L11_5
import TotientGrid_L1_0
import TotientGrid_L5_33
import TotientGrid_L6_23
import TotientGrid_L6_29
import TotientGrid_L7_20
import TotientGrid_L9_10
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid512x514 : Covered 512 514 := pair cell512 cell513
theorem grid537x546 : Covered 537 546 := pair grid537x541 grid541x546
theorem grid546x564 : Covered 546 564 := pair grid546x555 grid555x564
theorem grid575x578 : Covered 575 578 := pair cell575 grid576x578
theorem grid592x601 : Covered 592 601 := pair grid592x596 grid596x601
theorem grid601x610 : Covered 601 610 := pair grid601x605 grid605x610
theorem grid619x637 : Covered 619 637 := pair grid619x628 grid628x637
theorem grid637x641 : Covered 637 641 := pair grid637x639 grid639x641
end GoldbachEnergy
