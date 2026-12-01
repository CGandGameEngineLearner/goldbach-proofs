import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_42
import TotientGrid_L4_43
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell595 : Covered 595 596 := singleton (i := 595) (by rw [show 2*595 = 1190 by decide, phi1190]; decide +kernel)
theorem cell596 : Covered 596 597 := singleton (i := 596) (by rw [show 2*596 = 1192 by decide, phi1192]; decide +kernel)
theorem cell598 : Covered 598 599 := singleton (i := 598) (by rw [show 2*598 = 1196 by decide, phi1196]; decide +kernel)
theorem cell602 : Covered 602 603 := singleton (i := 602) (by rw [show 2*602 = 1204 by decide, phi1204]; decide +kernel)
theorem cell603 : Covered 603 604 := singleton (i := 603) (by rw [show 2*603 = 1206 by decide, phi1206]; decide +kernel)
theorem cell604 : Covered 604 605 := singleton (i := 604) (by rw [show 2*604 = 1208 by decide, phi1208]; decide +kernel)
theorem cell605 : Covered 605 606 := singleton (i := 605) (by rw [show 2*605 = 1210 by decide, phi1210]; decide +kernel)
theorem cell606 : Covered 606 607 := singleton (i := 606) (by rw [show 2*606 = 1212 by decide, phi1212]; decide +kernel)
end GoldbachEnergy
