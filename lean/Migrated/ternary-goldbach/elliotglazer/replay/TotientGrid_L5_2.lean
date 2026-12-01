import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_4
import TotientGrid_L4_1
import TotientGrid_L4_2
import TotientGrid_L4_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi80 : Nat.totient 80 = 32 := step (p := 2) (m := 40) (by decide +kernel) (by decide) phi40 (by decide +kernel)
theorem cell42 : Covered 42 43 := singleton (i := 42) (by rw [show 2*42 = 84 by decide, phi84]; decide +kernel)
theorem cell44 : Covered 44 45 := singleton (i := 44) (by rw [show 2*44 = 88 by decide, phi88]; decide +kernel)
theorem cell45 : Covered 45 46 := singleton (i := 45) (by rw [show 2*45 = 90 by decide, phi90]; decide +kernel)
theorem grid46x48 : Covered 46 48 := pair cell46 cell47
theorem cell50 : Covered 50 51 := singleton (i := 50) (by rw [show 2*50 = 100 by decide, phi100]; decide +kernel)
theorem cell52 : Covered 52 53 := singleton (i := 52) (by rw [show 2*52 = 104 by decide, phi104]; decide +kernel)
theorem phi108 : Nat.totient 108 = 36 := step (p := 2) (m := 54) (by decide +kernel) (by decide) phi54 (by decide +kernel)
end GoldbachEnergy
