import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_36
import TotientGrid_L3_70
import TotientGrid_L3_71
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1003 : Covered 1003 1004 := singleton (i := 1003) (by rw [show 2*1003 = 2006 by decide, phi2006]; decide +kernel)
theorem phi2008 : Nat.totient 2008 = 1000 := step (p := 2) (m := 1004) (by decide +kernel) (by decide) phi1004 (by decide +kernel)
theorem phi2010 : Nat.totient 2010 = 528 := step (p := 2) (m := 1005) (by decide +kernel) (by decide) phi1005 (by decide +kernel)
theorem cell1006 : Covered 1006 1007 := singleton (i := 1006) (by rw [show 2*1006 = 2012 by decide, phi2012]; decide +kernel)
theorem cell1007 : Covered 1007 1008 := singleton (i := 1007) (by rw [show 2*1007 = 2014 by decide, phi2014]; decide +kernel)
theorem phi2020 : Nat.totient 2020 = 800 := step (p := 2) (m := 1010) (by decide +kernel) (by decide) phi1010 (by decide +kernel)
theorem cell1011 : Covered 1011 1012 := singleton (i := 1011) (by rw [show 2*1011 = 2022 by decide, phi2022]; decide +kernel)
theorem phi2030 : Nat.totient 2030 = 672 := step (p := 2) (m := 1015) (by decide +kernel) (by decide) phi1015 (by decide +kernel)
end GoldbachEnergy
