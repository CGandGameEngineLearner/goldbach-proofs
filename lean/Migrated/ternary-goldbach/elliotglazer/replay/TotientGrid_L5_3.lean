import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_5
import TotientGrid_L4_2
import TotientGrid_L4_4
import TotientGrid_L4_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi112 : Nat.totient 112 = 48 := step (p := 2) (m := 56) (by decide +kernel) (by decide) phi56 (by decide +kernel)
theorem grid57x59 : Covered 57 59 := pair cell57 cell58
theorem phi120 : Nat.totient 120 = 32 := step (p := 2) (m := 60) (by decide +kernel) (by decide) phi60 (by decide +kernel)
theorem cell63 : Covered 63 64 := singleton (i := 63) (by rw [show 2*63 = 126 by decide, phi126]; decide +kernel)
theorem cell66 : Covered 66 67 := singleton (i := 66) (by rw [show 2*66 = 132 by decide, phi132]; decide +kernel)
theorem cell68 : Covered 68 69 := singleton (i := 68) (by rw [show 2*68 = 136 by decide, phi136]; decide +kernel)
theorem cell70 : Covered 70 71 := singleton (i := 70) (by rw [show 2*70 = 140 by decide, phi140]; decide +kernel)
theorem grid73x75 : Covered 73 75 := pair cell73 cell74
end GoldbachEnergy
