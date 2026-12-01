import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_3
import TotientGrid_L3_6
import TotientGrid_L3_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell85 : Covered 85 86 := singleton (i := 85) (by rw [show 2*85 = 170 by decide, phi170]; decide +kernel)
theorem cell86 : Covered 86 87 := singleton (i := 86) (by rw [show 2*86 = 172 by decide, phi172]; decide +kernel)
theorem cell87 : Covered 87 88 := singleton (i := 87) (by rw [show 2*87 = 174 by decide, phi174]; decide +kernel)
theorem cell91 : Covered 91 92 := singleton (i := 91) (by rw [show 2*91 = 182 by decide, phi182]; decide +kernel)
theorem phi184 : Nat.totient 184 = 88 := step (p := 2) (m := 92) (by decide +kernel) (by decide) phi92 (by decide +kernel)
theorem cell93 : Covered 93 94 := singleton (i := 93) (by rw [show 2*93 = 186 by decide, phi186]; decide +kernel)
theorem cell94 : Covered 94 95 := singleton (i := 94) (by rw [show 2*94 = 188 by decide, phi188]; decide +kernel)
theorem cell95 : Covered 95 96 := singleton (i := 95) (by rw [show 2*95 = 190 by decide, phi190]; decide +kernel)
end GoldbachEnergy
