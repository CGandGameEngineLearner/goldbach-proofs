import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_32
import TotientGrid_L3_33
import TotientGrid_L3_63
import TotientGrid_L3_64
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1812 : Nat.totient 1812 = 600 := step (p := 2) (m := 906) (by decide +kernel) (by decide) phi906 (by decide +kernel)
theorem phi1816 : Nat.totient 1816 = 904 := step (p := 2) (m := 908) (by decide +kernel) (by decide) phi908 (by decide +kernel)
theorem phi1818 : Nat.totient 1818 = 600 := step (p := 2) (m := 909) (by decide +kernel) (by decide) phi909 (by decide +kernel)
theorem cell913 : Covered 913 914 := singleton (i := 913) (by rw [show 2*913 = 1826 by decide, phi1826]; decide +kernel)
theorem cell914 : Covered 914 915 := singleton (i := 914) (by rw [show 2*914 = 1828 by decide, phi1828]; decide +kernel)
theorem phi1830 : Nat.totient 1830 = 480 := step (p := 2) (m := 915) (by decide +kernel) (by decide) phi915 (by decide +kernel)
theorem phi1832 : Nat.totient 1832 = 912 := step (p := 2) (m := 916) (by decide +kernel) (by decide) phi916 (by decide +kernel)
theorem cell917 : Covered 917 918 := singleton (i := 917) (by rw [show 2*917 = 1834 by decide, phi1834]; decide +kernel)
end GoldbachEnergy
