import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_17
import TotientGrid_L2_24
import TotientGrid_L2_46
import TotientGrid_L2_47
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1996 : Nat.totient 1996 = 996 := step (p := 2) (m := 998) (by decide +kernel) (by decide) phi998 (by decide +kernel)
theorem phi1001 : Nat.totient 1001 = 720 := step (p := 7) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
theorem phi2006 : Nat.totient 2006 = 928 := step (p := 2) (m := 1003) (by decide +kernel) (by decide) phi1003 (by decide +kernel)
theorem phi1005 : Nat.totient 1005 = 528 := step (p := 3) (m := 335) (by decide +kernel) (by decide) phi335 (by decide +kernel)
theorem phi2012 : Nat.totient 2012 = 1004 := step (p := 2) (m := 1006) (by decide +kernel) (by decide) phi1006 (by decide +kernel)
theorem phi2014 : Nat.totient 2014 = 936 := step (p := 2) (m := 1007) (by decide +kernel) (by decide) phi1007 (by decide +kernel)
theorem cell1009 : Covered 1009 1010 := singleton (i := 1009) (by rw [show 2*1009 = 2018 by decide, phi2018]; decide +kernel)
theorem phi2022 : Nat.totient 2022 = 672 := step (p := 2) (m := 1011) (by decide +kernel) (by decide) phi1011 (by decide +kernel)
end GoldbachEnergy
