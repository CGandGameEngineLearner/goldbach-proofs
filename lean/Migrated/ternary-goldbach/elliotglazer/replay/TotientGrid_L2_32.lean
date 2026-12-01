import Totient
import TotientGrid_L0_0
import TotientGrid_L1_15
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_4
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1346 : Nat.totient 1346 = 672 := step (p := 2) (m := 673) (by decide +kernel) (by decide) phi673 (by decide +kernel)
theorem phi1354 : Nat.totient 1354 = 676 := step (p := 2) (m := 677) (by decide +kernel) (by decide) phi677 (by decide +kernel)
theorem phi679 : Nat.totient 679 = 576 := step (p := 7) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi681 : Nat.totient 681 = 452 := step (p := 3) (m := 227) (by decide +kernel) (by decide) phi227 (by decide +kernel)
theorem phi1366 : Nat.totient 1366 = 682 := step (p := 2) (m := 683) (by decide +kernel) (by decide) phi683 (by decide +kernel)
theorem phi685 : Nat.totient 685 = 544 := step (p := 5) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem phi687 : Nat.totient 687 = 456 := step (p := 3) (m := 229) (by decide +kernel) (by decide) phi229 (by decide +kernel)
theorem phi689 : Nat.totient 689 = 624 := step (p := 13) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
end GoldbachEnergy
