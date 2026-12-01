import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_25
import TotientGrid_L3_37
import TotientGrid_L3_71
import TotientGrid_L3_72
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi2034 : Nat.totient 2034 = 672 := step (p := 2) (m := 1017) (by decide +kernel) (by decide) phi1017 (by decide +kernel)
theorem cell1018 : Covered 1018 1019 := singleton (i := 1018) (by rw [show 2*1018 = 2036 by decide, phi2036]; decide +kernel)
theorem phi2044 : Nat.totient 2044 = 864 := step (p := 2) (m := 1022) (by decide +kernel) (by decide) phi1022 (by decide +kernel)
theorem phi2046 : Nat.totient 2046 = 600 := step (p := 2) (m := 1023) (by decide +kernel) (by decide) phi1023 (by decide +kernel)
theorem phi2050 : Nat.totient 2050 = 800 := step (p := 2) (m := 1025) (by decide +kernel) (by decide) phi1025 (by decide +kernel)
theorem cell1027 : Covered 1027 1028 := singleton (i := 1027) (by rw [show 2*1027 = 2054 by decide, phi2054]; decide +kernel)
theorem phi2056 : Nat.totient 2056 = 1024 := step (p := 2) (m := 1028) (by decide +kernel) (by decide) phi1028 (by decide +kernel)
theorem phi1029 : Nat.totient 1029 = 588 := step (p := 3) (m := 343) (by decide +kernel) (by decide) phi343 (by decide +kernel)
end GoldbachEnergy
