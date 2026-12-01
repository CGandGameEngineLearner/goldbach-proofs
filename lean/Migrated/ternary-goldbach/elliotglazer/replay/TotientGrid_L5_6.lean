import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_7
import TotientGrid_L4_8
import TotientGrid_L4_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell105 : Covered 105 106 := singleton (i := 105) (by rw [show 2*105 = 210 by decide, phi210]; decide +kernel)
theorem cell110 : Covered 110 111 := singleton (i := 110) (by rw [show 2*110 = 220 by decide, phi220]; decide +kernel)
theorem cell114 : Covered 114 115 := singleton (i := 114) (by rw [show 2*114 = 228 by decide, phi228]; decide +kernel)
theorem cell116 : Covered 116 117 := singleton (i := 116) (by rw [show 2*116 = 232 by decide, phi232]; decide +kernel)
theorem cell117 : Covered 117 118 := singleton (i := 117) (by rw [show 2*117 = 234 by decide, phi234]; decide +kernel)
theorem grid118x120 : Covered 118 120 := pair cell118 cell119
theorem grid122x124 : Covered 122 124 := pair cell122 cell123
theorem cell124 : Covered 124 125 := singleton (i := 124) (by rw [show 2*124 = 248 by decide, phi248]; decide +kernel)
end GoldbachEnergy
