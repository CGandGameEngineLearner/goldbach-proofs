import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_40
import TotientGrid_L5_30
import TotientGrid_L5_31
import TotientGrid_L6_24
import TotientGrid_L6_25
import TotientGrid_L7_18
import TotientGrid_L7_19
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid534x537 : Covered 534 537 := pair cell534 grid535x537
theorem cell540 : Covered 540 541 := singleton (i := 540) (by rw [show 2*540 = 1080 by decide, phi1080]; decide +kernel)
theorem cell544 : Covered 544 545 := singleton (i := 544) (by rw [show 2*544 = 1088 by decide, phi1088]; decide +kernel)
theorem grid546x550 : Covered 546 550 := pair grid546x548 grid548x550
theorem grid552x555 : Covered 552 555 := pair cell552 grid553x555
theorem grid555x559 : Covered 555 559 := pair grid555x557 grid557x559
theorem cell560 : Covered 560 561 := singleton (i := 560) (by rw [show 2*560 = 1120 by decide, phi1120]; decide +kernel)
theorem grid566x568 : Covered 566 568 := pair cell566 cell567
end GoldbachEnergy
