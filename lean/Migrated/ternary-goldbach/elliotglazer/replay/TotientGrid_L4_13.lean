import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_14
import TotientGrid_L3_5
import TotientGrid_L3_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi364 : Nat.totient 364 = 144 := step (p := 2) (m := 182) (by decide +kernel) (by decide) phi182 (by decide +kernel)
theorem cell183 : Covered 183 184 := singleton (i := 183) (by rw [show 2*183 = 366 by decide, phi366]; decide +kernel)
theorem cell185 : Covered 185 186 := singleton (i := 185) (by rw [show 2*185 = 370 by decide, phi370]; decide +kernel)
theorem phi372 : Nat.totient 372 = 120 := step (p := 2) (m := 186) (by decide +kernel) (by decide) phi186 (by decide +kernel)
theorem cell187 : Covered 187 188 := singleton (i := 187) (by rw [show 2*187 = 374 by decide, phi374]; decide +kernel)
theorem phi376 : Nat.totient 376 = 184 := step (p := 2) (m := 188) (by decide +kernel) (by decide) phi188 (by decide +kernel)
theorem phi189 : Nat.totient 189 = 108 := step (p := 3) (m := 63) (by decide +kernel) (by decide) phi63 (by decide +kernel)
theorem phi380 : Nat.totient 380 = 144 := step (p := 2) (m := 190) (by decide +kernel) (by decide) phi190 (by decide +kernel)
end GoldbachEnergy
