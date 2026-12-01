import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_63
import TotientGrid_L5_25
import TotientGrid_L5_49
import TotientGrid_L5_50
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell868 : Covered 868 869 := singleton (i := 868) (by rw [show 2*868 = 1736 by decide, phi1736]; decide +kernel)
theorem cell870 : Covered 870 871 := singleton (i := 870) (by rw [show 2*870 = 1740 by decide, phi1740]; decide +kernel)
theorem cell872 : Covered 872 873 := singleton (i := 872) (by rw [show 2*872 = 1744 by decide, phi1744]; decide +kernel)
theorem cell875 : Covered 875 876 := singleton (i := 875) (by rw [show 2*875 = 1750 by decide, phi1750]; decide +kernel)
theorem cell876 : Covered 876 877 := singleton (i := 876) (by rw [show 2*876 = 1752 by decide, phi1752]; decide +kernel)
theorem phi1764 : Nat.totient 1764 = 504 := step (p := 2) (m := 882) (by decide +kernel) (by decide) phi882 (by decide +kernel)
theorem cell884 : Covered 884 885 := singleton (i := 884) (by rw [show 2*884 = 1768 by decide, phi1768]; decide +kernel)
theorem grid885x887 : Covered 885 887 := pair cell885 cell886
end GoldbachEnergy
