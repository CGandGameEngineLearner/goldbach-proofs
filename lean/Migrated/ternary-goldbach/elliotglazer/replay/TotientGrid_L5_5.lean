import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_3
import TotientGrid_L4_6
import TotientGrid_L4_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi180 : Nat.totient 180 = 48 := step (p := 2) (m := 90) (by decide +kernel) (by decide) phi90 (by decide +kernel)
theorem cell92 : Covered 92 93 := singleton (i := 92) (by rw [show 2*92 = 184 by decide, phi184]; decide +kernel)
theorem grid93x95 : Covered 93 95 := pair cell93 cell94
theorem cell98 : Covered 98 99 := singleton (i := 98) (by rw [show 2*98 = 196 by decide, phi196]; decide +kernel)
theorem cell99 : Covered 99 100 := singleton (i := 99) (by rw [show 2*99 = 198 by decide, phi198]; decide +kernel)
theorem phi200 : Nat.totient 200 = 80 := step (p := 2) (m := 100) (by decide +kernel) (by decide) phi100 (by decide +kernel)
theorem cell102 : Covered 102 103 := singleton (i := 102) (by rw [show 2*102 = 204 by decide, phi204]; decide +kernel)
theorem phi208 : Nat.totient 208 = 96 := step (p := 2) (m := 104) (by decide +kernel) (by decide) phi104 (by decide +kernel)
end GoldbachEnergy
