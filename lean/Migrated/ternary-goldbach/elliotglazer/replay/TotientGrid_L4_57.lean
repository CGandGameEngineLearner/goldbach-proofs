import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_29
import TotientGrid_L3_56
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell793 : Covered 793 794 := singleton (i := 793) (by rw [show 2*793 = 1586 by decide, phi1586]; decide +kernel)
theorem cell794 : Covered 794 795 := singleton (i := 794) (by rw [show 2*794 = 1588 by decide, phi1588]; decide +kernel)
theorem phi1590 : Nat.totient 1590 = 416 := step (p := 2) (m := 795) (by decide +kernel) (by decide) phi795 (by decide +kernel)
theorem phi1592 : Nat.totient 1592 = 792 := step (p := 2) (m := 796) (by decide +kernel) (by decide) phi796 (by decide +kernel)
theorem cell799 : Covered 799 800 := singleton (i := 799) (by rw [show 2*799 = 1598 by decide, phi1598]; decide +kernel)
theorem phi1602 : Nat.totient 1602 = 528 := step (p := 2) (m := 801) (by decide +kernel) (by decide) phi801 (by decide +kernel)
theorem cell802 : Covered 802 803 := singleton (i := 802) (by rw [show 2*802 = 1604 by decide, phi1604]; decide +kernel)
theorem cell803 : Covered 803 804 := singleton (i := 803) (by rw [show 2*803 = 1606 by decide, phi1606]; decide +kernel)
end GoldbachEnergy
