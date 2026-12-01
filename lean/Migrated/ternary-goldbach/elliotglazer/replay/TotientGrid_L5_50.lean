import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_31
import TotientGrid_L4_32
import TotientGrid_L4_62
import TotientGrid_L4_63
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell873 : Covered 873 874 := singleton (i := 873) (by rw [show 2*873 = 1746 by decide, phi1746]; decide +kernel)
theorem cell874 : Covered 874 875 := singleton (i := 874) (by rw [show 2*874 = 1748 by decide, phi1748]; decide +kernel)
theorem phi1750 : Nat.totient 1750 = 600 := step (p := 2) (m := 875) (by decide +kernel) (by decide) phi875 (by decide +kernel)
theorem phi1752 : Nat.totient 1752 = 576 := step (p := 2) (m := 876) (by decide +kernel) (by decide) phi876 (by decide +kernel)
theorem grid878x880 : Covered 878 880 := pair cell878 cell879
theorem phi1768 : Nat.totient 1768 = 768 := step (p := 2) (m := 884) (by decide +kernel) (by decide) phi884 (by decide +kernel)
theorem cell885 : Covered 885 886 := singleton (i := 885) (by rw [show 2*885 = 1770 by decide, phi1770]; decide +kernel)
theorem cell890 : Covered 890 891 := singleton (i := 890) (by rw [show 2*890 = 1780 by decide, phi1780]; decide +kernel)
end GoldbachEnergy
