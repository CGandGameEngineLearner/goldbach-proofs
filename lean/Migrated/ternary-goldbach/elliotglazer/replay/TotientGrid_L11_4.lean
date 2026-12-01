import Totient
import TotientGrid_L0_0
import TotientGrid_L10_6
import TotientGrid_L10_7
import TotientGrid_L1_0
import TotientGrid_L3_34
import TotientGrid_L3_41
import TotientGrid_L5_31
import TotientGrid_L8_12
import TotientGrid_L8_13
import TotientGrid_L8_14
import TotientGrid_L9_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid479x482 : Covered 479 482 := pair cell479 grid480x482
theorem grid482x491 : Covered 482 491 := pair grid482x486 grid486x491
theorem grid500x505 : Covered 500 505 := pair grid500x502 grid502x505
theorem cell512 : Covered 512 513 := singleton (i := 512) (by rw [show 2*512 = 1024 by decide, phi1024]; decide +kernel)
theorem grid528x537 : Covered 528 537 := pair grid528x532 grid532x537
theorem grid541x546 : Covered 541 546 := pair grid541x543 grid543x546
theorem grid555x564 : Covered 555 564 := pair grid555x559 grid559x564
theorem grid576x578 : Covered 576 578 := pair cell576 cell577
end GoldbachEnergy
