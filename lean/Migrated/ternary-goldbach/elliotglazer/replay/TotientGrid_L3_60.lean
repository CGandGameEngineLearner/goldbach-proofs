import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_14
import TotientGrid_L2_21
import TotientGrid_L2_40
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell853 : Covered 853 854 := singleton (i := 853) (by rw [show 2*853 = 1706 by decide, phi1706]; decide +kernel)
theorem cell857 : Covered 857 858 := singleton (i := 857) (by rw [show 2*857 = 1714 by decide, phi1714]; decide +kernel)
theorem cell859 : Covered 859 860 := singleton (i := 859) (by rw [show 2*859 = 1718 by decide, phi1718]; decide +kernel)
theorem phi861 : Nat.totient 861 = 480 := step (p := 3) (m := 287) (by decide +kernel) (by decide) phi287 (by decide +kernel)
theorem phi1724 : Nat.totient 1724 = 860 := step (p := 2) (m := 862) (by decide +kernel) (by decide) phi862 (by decide +kernel)
theorem cell863 : Covered 863 864 := singleton (i := 863) (by rw [show 2*863 = 1726 by decide, phi1726]; decide +kernel)
theorem phi1730 : Nat.totient 1730 = 688 := step (p := 2) (m := 865) (by decide +kernel) (by decide) phi865 (by decide +kernel)
theorem phi1732 : Nat.totient 1732 = 864 := step (p := 2) (m := 866) (by decide +kernel) (by decide) phi866 (by decide +kernel)
end GoldbachEnergy
