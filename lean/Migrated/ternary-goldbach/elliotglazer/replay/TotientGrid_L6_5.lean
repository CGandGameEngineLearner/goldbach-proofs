import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_9
import TotientGrid_L5_3
import TotientGrid_L5_6
import TotientGrid_L5_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid116x118 : Covered 116 118 := pair cell116 cell117
theorem phi240 : Nat.totient 240 = 64 := step (p := 2) (m := 120) (by decide +kernel) (by decide) phi120 (by decide +kernel)
theorem cell126 : Covered 126 127 := singleton (i := 126) (by rw [show 2*126 = 252 by decide, phi252]; decide +kernel)
theorem grid129x131 : Covered 129 131 := pair cell129 cell130
theorem cell132 : Covered 132 133 := singleton (i := 132) (by rw [show 2*132 = 264 by decide, phi264]; decide +kernel)
theorem cell135 : Covered 135 136 := singleton (i := 135) (by rw [show 2*135 = 270 by decide, phi270]; decide +kernel)
theorem cell136 : Covered 136 137 := singleton (i := 136) (by rw [show 2*136 = 272 by decide, phi272]; decide +kernel)
theorem cell140 : Covered 140 141 := singleton (i := 140) (by rw [show 2*140 = 280 by decide, phi280]; decide +kernel)
end GoldbachEnergy
