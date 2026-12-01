import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_71
import TotientGrid_L4_73
import TotientGrid_L4_74
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1018x1020 : Covered 1018 1020 := pair cell1018 cell1019
theorem cell1022 : Covered 1022 1023 := singleton (i := 1022) (by rw [show 2*1022 = 2044 by decide, phi2044]; decide +kernel)
theorem cell1023 : Covered 1023 1024 := singleton (i := 1023) (by rw [show 2*1023 = 2046 by decide, phi2046]; decide +kernel)
theorem cell1025 : Covered 1025 1026 := singleton (i := 1025) (by rw [show 2*1025 = 2050 by decide, phi2050]; decide +kernel)
theorem cell1028 : Covered 1028 1029 := singleton (i := 1028) (by rw [show 2*1028 = 2056 by decide, phi2056]; decide +kernel)
theorem phi2058 : Nat.totient 2058 = 588 := step (p := 2) (m := 1029) (by decide +kernel) (by decide) phi1029 (by decide +kernel)
theorem cell1030 : Covered 1030 1031 := singleton (i := 1030) (by rw [show 2*1030 = 2060 by decide, phi2060]; decide +kernel)
theorem cell1034 : Covered 1034 1035 := singleton (i := 1034) (by rw [show 2*1034 = 2068 by decide, phi2068]; decide +kernel)
end GoldbachEnergy
