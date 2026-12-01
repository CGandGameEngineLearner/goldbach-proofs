import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_10
import TotientGrid_L1_2
import TotientGrid_L1_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi842 : Nat.totient 842 = 420 := step (p := 2) (m := 421) (by decide +kernel) (by decide) phi421 (by decide +kernel)
theorem phi427 : Nat.totient 427 = 360 := step (p := 7) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi862 : Nat.totient 862 = 430 := step (p := 2) (m := 431) (by decide +kernel) (by decide) phi431 (by decide +kernel)
theorem phi866 : Nat.totient 866 = 432 := step (p := 2) (m := 433) (by decide +kernel) (by decide) phi433 (by decide +kernel)
theorem phi437 : Nat.totient 437 = 396 := step (p := 19) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi878 : Nat.totient 878 = 438 := step (p := 2) (m := 439) (by decide +kernel) (by decide) phi439 (by decide +kernel)
theorem phi886 : Nat.totient 886 = 442 := step (p := 2) (m := 443) (by decide +kernel) (by decide) phi443 (by decide +kernel)
theorem phi445 : Nat.totient 445 = 352 := step (p := 5) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
end GoldbachEnergy
