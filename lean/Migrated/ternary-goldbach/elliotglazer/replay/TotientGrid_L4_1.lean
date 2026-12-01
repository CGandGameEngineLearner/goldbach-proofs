import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_0
import TotientGrid_L3_1
import TotientGrid_L3_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell15 : Covered 15 16 := singleton (i := 15) (by rw [show 2*15 = 30 by decide, phi30]; decide +kernel)
theorem phi36 : Nat.totient 36 = 12 := step (p := 2) (m := 18) (by decide +kernel) (by decide) phi18 (by decide +kernel)
theorem phi40 : Nat.totient 40 = 16 := step (p := 2) (m := 20) (by decide +kernel) (by decide) phi20 (by decide +kernel)
theorem cell21 : Covered 21 22 := singleton (i := 21) (by rw [show 2*21 = 42 by decide, phi42]; decide +kernel)
theorem cell22 : Covered 22 23 := singleton (i := 22) (by rw [show 2*22 = 44 by decide, phi44]; decide +kernel)
theorem cell25 : Covered 25 26 := singleton (i := 25) (by rw [show 2*25 = 50 by decide, phi50]; decide +kernel)
theorem cell26 : Covered 26 27 := singleton (i := 26) (by rw [show 2*26 = 52 by decide, phi52]; decide +kernel)
theorem phi54 : Nat.totient 54 = 18 := step (p := 2) (m := 27) (by decide +kernel) (by decide) phi27 (by decide +kernel)
end GoldbachEnergy
