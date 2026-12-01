import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_5
import TotientGrid_L4_6
import TotientGrid_L5_2
import TotientGrid_L5_4
import TotientGrid_L5_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid75x77 : Covered 75 77 := pair cell75 cell76
theorem grid77x79 : Covered 77 79 := pair cell77 cell78
theorem phi160 : Nat.totient 160 = 64 := step (p := 2) (m := 80) (by decide +kernel) (by decide) phi80 (by decide +kernel)
theorem cell81 : Covered 81 82 := singleton (i := 81) (by rw [show 2*81 = 162 by decide, phi162]; decide +kernel)
theorem cell84 : Covered 84 85 := singleton (i := 84) (by rw [show 2*84 = 168 by decide, phi168]; decide +kernel)
theorem cell88 : Covered 88 89 := singleton (i := 88) (by rw [show 2*88 = 176 by decide, phi176]; decide +kernel)
theorem cell90 : Covered 90 91 := singleton (i := 90) (by rw [show 2*90 = 180 by decide, phi180]; decide +kernel)
theorem grid91x93 : Covered 91 93 := pair cell91 cell92
end GoldbachEnergy
