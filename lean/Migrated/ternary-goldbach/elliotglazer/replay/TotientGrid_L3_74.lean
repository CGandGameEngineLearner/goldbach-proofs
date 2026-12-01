import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_17
import TotientGrid_L2_49
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1061 : Covered 1061 1062 := singleton (i := 1061) (by rw [show 2*1061 = 2122 by decide, phi2122]; decide +kernel)
theorem cell1063 : Covered 1063 1064 := singleton (i := 1063) (by rw [show 2*1063 = 2126 by decide, phi2126]; decide +kernel)
theorem phi1065 : Nat.totient 1065 = 560 := step (p := 3) (m := 355) (by decide +kernel) (by decide) phi355 (by decide +kernel)
theorem phi2134 : Nat.totient 2134 = 960 := step (p := 2) (m := 1067) (by decide +kernel) (by decide) phi1067 (by decide +kernel)
theorem cell1069 : Covered 1069 1070 := singleton (i := 1069) (by rw [show 2*1069 = 2138 by decide, phi2138]; decide +kernel)
theorem phi2146 : Nat.totient 2146 = 1008 := step (p := 2) (m := 1073) (by decide +kernel) (by decide) phi1073 (by decide +kernel)
theorem phi1075 : Nat.totient 1075 = 840 := step (p := 5) (m := 215) (by decide +kernel) (by decide) phi215 (by decide +kernel)
theorem phi2154 : Nat.totient 2154 = 716 := step (p := 2) (m := 1077) (by decide +kernel) (by decide) phi1077 (by decide +kernel)
end GoldbachEnergy
