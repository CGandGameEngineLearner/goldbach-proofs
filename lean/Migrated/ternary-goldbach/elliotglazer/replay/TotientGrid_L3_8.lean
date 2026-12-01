import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_2
import TotientGrid_L2_3
import TotientGrid_L2_5
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell101 : Covered 101 102 := singleton (i := 101) (by rw [show 2*101 = 202 by decide, phi202]; decide +kernel)
theorem cell103 : Covered 103 104 := singleton (i := 103) (by rw [show 2*103 = 206 by decide, phi206]; decide +kernel)
theorem phi105 : Nat.totient 105 = 48 := step (p := 3) (m := 35) (by decide +kernel) (by decide) phi35 (by decide +kernel)
theorem phi212 : Nat.totient 212 = 104 := step (p := 2) (m := 106) (by decide +kernel) (by decide) phi106 (by decide +kernel)
theorem cell107 : Covered 107 108 := singleton (i := 107) (by rw [show 2*107 = 214 by decide, phi214]; decide +kernel)
theorem cell109 : Covered 109 110 := singleton (i := 109) (by rw [show 2*109 = 218 by decide, phi218]; decide +kernel)
theorem phi222 : Nat.totient 222 = 72 := step (p := 2) (m := 111) (by decide +kernel) (by decide) phi111 (by decide +kernel)
theorem cell113 : Covered 113 114 := singleton (i := 113) (by rw [show 2*113 = 226 by decide, phi226]; decide +kernel)
end GoldbachEnergy
