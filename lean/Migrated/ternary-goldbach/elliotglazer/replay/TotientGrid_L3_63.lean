import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_15
import TotientGrid_L2_22
import TotientGrid_L2_42
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1796 : Nat.totient 1796 = 896 := step (p := 2) (m := 898) (by decide +kernel) (by decide) phi898 (by decide +kernel)
theorem phi1798 : Nat.totient 1798 = 840 := step (p := 2) (m := 899) (by decide +kernel) (by decide) phi899 (by decide +kernel)
theorem phi1802 : Nat.totient 1802 = 832 := step (p := 2) (m := 901) (by decide +kernel) (by decide) phi901 (by decide +kernel)
theorem phi903 : Nat.totient 903 = 504 := step (p := 3) (m := 301) (by decide +kernel) (by decide) phi301 (by decide +kernel)
theorem phi1810 : Nat.totient 1810 = 720 := step (p := 2) (m := 905) (by decide +kernel) (by decide) phi905 (by decide +kernel)
theorem cell907 : Covered 907 908 := singleton (i := 907) (by rw [show 2*907 = 1814 by decide, phi1814]; decide +kernel)
theorem phi909 : Nat.totient 909 = 600 := step (p := 3) (m := 303) (by decide +kernel) (by decide) phi303 (by decide +kernel)
theorem cell911 : Covered 911 912 := singleton (i := 911) (by rw [show 2*911 = 1822 by decide, phi1822]; decide +kernel)
end GoldbachEnergy
