import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_48
import TotientGrid_L4_48
import TotientGrid_L5_19
import TotientGrid_L5_38
import TotientGrid_L5_39
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid668x670 : Covered 668 670 := pair cell668 cell669
theorem phi1350 : Nat.totient 1350 = 360 := step (p := 2) (m := 675) (by decide +kernel) (by decide) phi675 (by decide +kernel)
theorem cell676 : Covered 676 677 := singleton (i := 676) (by rw [show 2*676 = 1352 by decide, phi1352]; decide +kernel)
theorem grid677x679 : Covered 677 679 := pair cell677 cell678
theorem phi1360 : Nat.totient 1360 = 512 := step (p := 2) (m := 680) (by decide +kernel) (by decide) phi680 (by decide +kernel)
theorem grid682x684 : Covered 682 684 := pair cell682 cell683
theorem phi1368 : Nat.totient 1368 = 432 := step (p := 2) (m := 684) (by decide +kernel) (by decide) phi684 (by decide +kernel)
theorem cell686 : Covered 686 687 := singleton (i := 686) (by rw [show 2*686 = 1372 by decide, phi1372]; decide +kernel)
end GoldbachEnergy
