import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_58
import TotientGrid_L6_37
import TotientGrid_L6_38
import TotientGrid_L7_13
import TotientGrid_L7_27
import TotientGrid_L7_28
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid786x791 : Covered 786 791 := pair grid786x788 grid788x791
theorem cell792 : Covered 792 793 := singleton (i := 792) (by rw [show 2*792 = 1584 by decide, phi1584]; decide +kernel)
theorem phi1600 : Nat.totient 1600 = 640 := step (p := 2) (m := 800) (by decide +kernel) (by decide) phi800 (by decide +kernel)
theorem grid801x805 : Covered 801 805 := pair grid801x803 grid803x805
theorem grid807x810 : Covered 807 810 := pair cell807 grid808x810
theorem cell810 : Covered 810 811 := singleton (i := 810) (by rw [show 2*810 = 1620 by decide, phi1620]; decide +kernel)
theorem cell816 : Covered 816 817 := singleton (i := 816) (by rw [show 2*816 = 1632 by decide, phi1632]; decide +kernel)
theorem grid819x823 : Covered 819 823 := pair grid819x821 grid821x823
end GoldbachEnergy
