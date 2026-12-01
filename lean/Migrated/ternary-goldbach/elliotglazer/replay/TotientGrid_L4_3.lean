import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_1
import TotientGrid_L3_2
import TotientGrid_L3_3
import TotientGrid_L3_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi88 : Nat.totient 88 = 40 := step (p := 2) (m := 44) (by decide +kernel) (by decide) phi44 (by decide +kernel)
theorem phi90 : Nat.totient 90 = 24 := step (p := 2) (m := 45) (by decide +kernel) (by decide) phi45 (by decide +kernel)
theorem cell46 : Covered 46 47 := singleton (i := 46) (by rw [show 2*46 = 92 by decide, phi92]; decide +kernel)
theorem cell49 : Covered 49 50 := singleton (i := 49) (by rw [show 2*49 = 98 by decide, phi98]; decide +kernel)
theorem phi100 : Nat.totient 100 = 40 := step (p := 2) (m := 50) (by decide +kernel) (by decide) phi50 (by decide +kernel)
theorem cell51 : Covered 51 52 := singleton (i := 51) (by rw [show 2*51 = 102 by decide, phi102]; decide +kernel)
theorem phi104 : Nat.totient 104 = 48 := step (p := 2) (m := 52) (by decide +kernel) (by decide) phi52 (by decide +kernel)
theorem cell55 : Covered 55 56 := singleton (i := 55) (by rw [show 2*55 = 110 by decide, phi110]; decide +kernel)
end GoldbachEnergy
