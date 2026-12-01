import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_15
import TotientGrid_L1_16
import TotientGrid_L1_3
import TotientGrid_L1_4
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1382 : Nat.totient 1382 = 690 := step (p := 2) (m := 691) (by decide +kernel) (by decide) phi691 (by decide +kernel)
theorem phi695 : Nat.totient 695 = 552 := step (p := 5) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi697 : Nat.totient 697 = 640 := step (p := 17) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi699 : Nat.totient 699 = 464 := step (p := 3) (m := 233) (by decide +kernel) (by decide) phi233 (by decide +kernel)
theorem phi1402 : Nat.totient 1402 = 700 := step (p := 2) (m := 701) (by decide +kernel) (by decide) phi701 (by decide +kernel)
theorem phi703 : Nat.totient 703 = 648 := step (p := 19) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi707 : Nat.totient 707 = 600 := step (p := 7) (m := 101) (by decide +kernel) (by decide) phi101 (by decide +kernel)
theorem phi1418 : Nat.totient 1418 = 708 := step (p := 2) (m := 709) (by decide +kernel) (by decide) phi709 (by decide +kernel)
end GoldbachEnergy
