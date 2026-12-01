import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_6
import TotientGrid_L4_2
import TotientGrid_L4_3
import TotientGrid_L4_5
import TotientGrid_L4_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell75 : Covered 75 76 := singleton (i := 75) (by rw [show 2*75 = 150 by decide, phi150]; decide +kernel)
theorem cell76 : Covered 76 77 := singleton (i := 76) (by rw [show 2*76 = 152 by decide, phi152]; decide +kernel)
theorem cell78 : Covered 78 79 := singleton (i := 78) (by rw [show 2*78 = 156 by decide, phi156]; decide +kernel)
theorem phi162 : Nat.totient 162 = 54 := step (p := 2) (m := 81) (by decide +kernel) (by decide) phi81 (by decide +kernel)
theorem grid82x84 : Covered 82 84 := pair cell82 cell83
theorem phi168 : Nat.totient 168 = 48 := step (p := 2) (m := 84) (by decide +kernel) (by decide) phi84 (by decide +kernel)
theorem grid86x88 : Covered 86 88 := pair cell86 cell87
theorem phi176 : Nat.totient 176 = 80 := step (p := 2) (m := 88) (by decide +kernel) (by decide) phi88 (by decide +kernel)
end GoldbachEnergy
