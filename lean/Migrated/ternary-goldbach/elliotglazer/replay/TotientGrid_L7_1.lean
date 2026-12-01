import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_3
import TotientGrid_L3_4
import TotientGrid_L3_5
import TotientGrid_L4_2
import TotientGrid_L4_3
import TotientGrid_L6_1
import TotientGrid_L6_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid35x37 : Covered 35 37 := pair cell35 cell36
theorem grid39x41 : Covered 39 41 := pair cell39 cell40
theorem grid43x46 : Covered 43 46 := pair cell43 grid44x46
theorem cell48 : Covered 48 49 := singleton (i := 48) (by rw [show 2*48 = 96 by decide, phi96]; decide +kernel)
theorem grid53x55 : Covered 53 55 := pair cell53 cell54
theorem grid55x57 : Covered 55 57 := pair cell55 cell56
theorem grid59x61 : Covered 59 61 := pair cell59 cell60
theorem grid61x64 : Covered 61 64 := pair cell61 grid62x64
end GoldbachEnergy
