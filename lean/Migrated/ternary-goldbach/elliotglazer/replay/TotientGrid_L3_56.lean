import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_13
import TotientGrid_L2_19
import TotientGrid_L2_37
import TotientGrid_L2_38
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1586 : Nat.totient 1586 = 720 := step (p := 2) (m := 793) (by decide +kernel) (by decide) phi793 (by decide +kernel)
theorem phi1588 : Nat.totient 1588 = 792 := step (p := 2) (m := 794) (by decide +kernel) (by decide) phi794 (by decide +kernel)
theorem phi795 : Nat.totient 795 = 416 := step (p := 3) (m := 265) (by decide +kernel) (by decide) phi265 (by decide +kernel)
theorem cell797 : Covered 797 798 := singleton (i := 797) (by rw [show 2*797 = 1594 by decide, phi1594]; decide +kernel)
theorem phi1598 : Nat.totient 1598 = 736 := step (p := 2) (m := 799) (by decide +kernel) (by decide) phi799 (by decide +kernel)
theorem phi801 : Nat.totient 801 = 528 := step (p := 3) (m := 267) (by decide +kernel) (by decide) phi267 (by decide +kernel)
theorem phi1604 : Nat.totient 1604 = 800 := step (p := 2) (m := 802) (by decide +kernel) (by decide) phi802 (by decide +kernel)
theorem phi1606 : Nat.totient 1606 = 720 := step (p := 2) (m := 803) (by decide +kernel) (by decide) phi803 (by decide +kernel)
end GoldbachEnergy
