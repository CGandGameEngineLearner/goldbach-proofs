import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_36
import TotientGrid_L4_72
import TotientGrid_L4_73
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1004 : Covered 1004 1005 := singleton (i := 1004) (by rw [show 2*1004 = 2008 by decide, phi2008]; decide +kernel)
theorem cell1005 : Covered 1005 1006 := singleton (i := 1005) (by rw [show 2*1005 = 2010 by decide, phi2010]; decide +kernel)
theorem cell1010 : Covered 1010 1011 := singleton (i := 1010) (by rw [show 2*1010 = 2020 by decide, phi2020]; decide +kernel)
theorem phi2024 : Nat.totient 2024 = 880 := step (p := 2) (m := 1012) (by decide +kernel) (by decide) phi1012 (by decide +kernel)
theorem phi2028 : Nat.totient 2028 = 624 := step (p := 2) (m := 1014) (by decide +kernel) (by decide) phi1014 (by decide +kernel)
theorem cell1015 : Covered 1015 1016 := singleton (i := 1015) (by rw [show 2*1015 = 2030 by decide, phi2030]; decide +kernel)
theorem phi2032 : Nat.totient 2032 = 1008 := step (p := 2) (m := 1016) (by decide +kernel) (by decide) phi1016 (by decide +kernel)
theorem cell1017 : Covered 1017 1018 := singleton (i := 1017) (by rw [show 2*1017 = 2034 by decide, phi2034]; decide +kernel)
end GoldbachEnergy
