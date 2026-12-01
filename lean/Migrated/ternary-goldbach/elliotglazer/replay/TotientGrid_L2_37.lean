import Totient
import TotientGrid_L0_0
import TotientGrid_L1_17
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_4
import TotientGrid_L1_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi781 : Nat.totient 781 = 700 := step (p := 11) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
theorem phi785 : Nat.totient 785 = 624 := step (p := 5) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi1574 : Nat.totient 1574 = 786 := step (p := 2) (m := 787) (by decide +kernel) (by decide) phi787 (by decide +kernel)
theorem phi789 : Nat.totient 789 = 524 := step (p := 3) (m := 263) (by decide +kernel) (by decide) phi263 (by decide +kernel)
theorem phi791 : Nat.totient 791 = 672 := step (p := 7) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem phi793 : Nat.totient 793 = 720 := step (p := 13) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi1594 : Nat.totient 1594 = 796 := step (p := 2) (m := 797) (by decide +kernel) (by decide) phi797 (by decide +kernel)
theorem phi799 : Nat.totient 799 = 736 := step (p := 17) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
end GoldbachEnergy
