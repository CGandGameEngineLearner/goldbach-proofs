import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_17
import TotientGrid_L1_2
import TotientGrid_L1_4
import TotientGrid_L1_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi803 : Nat.totient 803 = 720 := step (p := 11) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi807 : Nat.totient 807 = 536 := step (p := 3) (m := 269) (by decide +kernel) (by decide) phi269 (by decide +kernel)
theorem phi1618 : Nat.totient 1618 = 808 := step (p := 2) (m := 809) (by decide +kernel) (by decide) phi809 (by decide +kernel)
theorem phi1622 : Nat.totient 1622 = 810 := step (p := 2) (m := 811) (by decide +kernel) (by decide) phi811 (by decide +kernel)
theorem phi813 : Nat.totient 813 = 540 := step (p := 3) (m := 271) (by decide +kernel) (by decide) phi271 (by decide +kernel)
theorem phi815 : Nat.totient 815 = 648 := step (p := 5) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
theorem phi817 : Nat.totient 817 = 756 := step (p := 19) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi1642 : Nat.totient 1642 = 820 := step (p := 2) (m := 821) (by decide +kernel) (by decide) phi821 (by decide +kernel)
end GoldbachEnergy
