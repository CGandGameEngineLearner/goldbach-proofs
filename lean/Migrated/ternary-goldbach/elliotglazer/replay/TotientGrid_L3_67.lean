import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_16
import TotientGrid_L2_23
import TotientGrid_L2_44
import TotientGrid_L2_45
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1910 : Nat.totient 1910 = 760 := step (p := 2) (m := 955) (by decide +kernel) (by decide) phi955 (by decide +kernel)
theorem phi957 : Nat.totient 957 = 560 := step (p := 3) (m := 319) (by decide +kernel) (by decide) phi319 (by decide +kernel)
theorem phi1916 : Nat.totient 1916 = 956 := step (p := 2) (m := 958) (by decide +kernel) (by decide) phi958 (by decide +kernel)
theorem phi1918 : Nat.totient 1918 = 816 := step (p := 2) (m := 959) (by decide +kernel) (by decide) phi959 (by decide +kernel)
theorem phi1922 : Nat.totient 1922 = 930 := step (p := 2) (m := 961) (by decide +kernel) (by decide) phi961 (by decide +kernel)
theorem phi963 : Nat.totient 963 = 636 := step (p := 3) (m := 321) (by decide +kernel) (by decide) phi321 (by decide +kernel)
theorem phi1930 : Nat.totient 1930 = 768 := step (p := 2) (m := 965) (by decide +kernel) (by decide) phi965 (by decide +kernel)
theorem cell967 : Covered 967 968 := singleton (i := 967) (by rw [show 2*967 = 1934 by decide, phi1934]; decide +kernel)
end GoldbachEnergy
