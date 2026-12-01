import Totient
import TotientGrid_L0_0
import TotientGrid_L1_16
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_4
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi737 : Nat.totient 737 = 660 := step (p := 11) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi1478 : Nat.totient 1478 = 738 := step (p := 2) (m := 739) (by decide +kernel) (by decide) phi739 (by decide +kernel)
theorem phi1486 : Nat.totient 1486 = 742 := step (p := 2) (m := 743) (by decide +kernel) (by decide) phi743 (by decide +kernel)
theorem phi745 : Nat.totient 745 = 592 := step (p := 5) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem phi749 : Nat.totient 749 = 636 := step (p := 7) (m := 107) (by decide +kernel) (by decide) phi107 (by decide +kernel)
theorem phi1502 : Nat.totient 1502 = 750 := step (p := 2) (m := 751) (by decide +kernel) (by decide) phi751 (by decide +kernel)
theorem phi753 : Nat.totient 753 = 500 := step (p := 3) (m := 251) (by decide +kernel) (by decide) phi251 (by decide +kernel)
theorem phi755 : Nat.totient 755 = 600 := step (p := 5) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
end GoldbachEnergy
