import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_4
import TotientGrid_L3_7
import TotientGrid_L3_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi196 : Nat.totient 196 = 84 := step (p := 2) (m := 98) (by decide +kernel) (by decide) phi98 (by decide +kernel)
theorem phi198 : Nat.totient 198 = 60 := step (p := 2) (m := 99) (by decide +kernel) (by decide) phi99 (by decide +kernel)
theorem phi204 : Nat.totient 204 = 64 := step (p := 2) (m := 102) (by decide +kernel) (by decide) phi102 (by decide +kernel)
theorem phi210 : Nat.totient 210 = 48 := step (p := 2) (m := 105) (by decide +kernel) (by decide) phi105 (by decide +kernel)
theorem cell106 : Covered 106 107 := singleton (i := 106) (by rw [show 2*106 = 212 by decide, phi212]; decide +kernel)
theorem phi220 : Nat.totient 220 = 80 := step (p := 2) (m := 110) (by decide +kernel) (by decide) phi110 (by decide +kernel)
theorem cell111 : Covered 111 112 := singleton (i := 111) (by rw [show 2*111 = 222 by decide, phi222]; decide +kernel)
theorem phi228 : Nat.totient 228 = 72 := step (p := 2) (m := 114) (by decide +kernel) (by decide) phi114 (by decide +kernel)
end GoldbachEnergy
