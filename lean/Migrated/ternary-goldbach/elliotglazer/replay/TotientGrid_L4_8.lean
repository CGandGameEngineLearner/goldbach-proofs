import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_4
import TotientGrid_L3_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell115 : Covered 115 116 := singleton (i := 115) (by rw [show 2*115 = 230 by decide, phi230]; decide +kernel)
theorem phi232 : Nat.totient 232 = 112 := step (p := 2) (m := 116) (by decide +kernel) (by decide) phi116 (by decide +kernel)
theorem phi234 : Nat.totient 234 = 72 := step (p := 2) (m := 117) (by decide +kernel) (by decide) phi117 (by decide +kernel)
theorem cell118 : Covered 118 119 := singleton (i := 118) (by rw [show 2*118 = 236 by decide, phi236]; decide +kernel)
theorem cell119 : Covered 119 120 := singleton (i := 119) (by rw [show 2*119 = 238 by decide, phi238]; decide +kernel)
theorem cell121 : Covered 121 122 := singleton (i := 121) (by rw [show 2*121 = 242 by decide, phi242]; decide +kernel)
theorem cell122 : Covered 122 123 := singleton (i := 122) (by rw [show 2*122 = 244 by decide, phi244]; decide +kernel)
theorem cell123 : Covered 123 124 := singleton (i := 123) (by rw [show 2*123 = 246 by decide, phi246]; decide +kernel)
end GoldbachEnergy
