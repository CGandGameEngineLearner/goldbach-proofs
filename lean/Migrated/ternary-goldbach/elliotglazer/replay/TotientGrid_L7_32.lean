import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_63
import TotientGrid_L5_52
import TotientGrid_L6_20
import TotientGrid_L6_21
import TotientGrid_L6_42
import TotientGrid_L6_43
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid907x910 : Covered 907 910 := pair cell907 grid908x910
theorem grid910x912 : Covered 910 912 := pair cell910 cell911
theorem phi1824 : Nat.totient 1824 = 576 := step (p := 2) (m := 912) (by decide +kernel) (by decide) phi912 (by decide +kernel)
theorem cell918 : Covered 918 919 := singleton (i := 918) (by rw [show 2*918 = 1836 by decide, phi1836]; decide +kernel)
theorem cell920 : Covered 920 921 := singleton (i := 920) (by rw [show 2*920 = 1840 by decide, phi1840]; decide +kernel)
theorem cell924 : Covered 924 925 := singleton (i := 924) (by rw [show 2*924 = 1848 by decide, phi1848]; decide +kernel)
theorem grid925x928 : Covered 925 928 := pair cell925 grid926x928
theorem phi1856 : Nat.totient 1856 = 896 := step (p := 2) (m := 928) (by decide +kernel) (by decide) phi928 (by decide +kernel)
end GoldbachEnergy
