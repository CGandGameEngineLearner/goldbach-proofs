import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_17
import TotientGrid_L2_24
import TotientGrid_L2_47
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1013 : Covered 1013 1014 := singleton (i := 1013) (by rw [show 2*1013 = 2026 by decide, phi2026]; decide +kernel)
theorem phi1015 : Nat.totient 1015 = 672 := step (p := 5) (m := 203) (by decide +kernel) (by decide) phi203 (by decide +kernel)
theorem phi1017 : Nat.totient 1017 = 672 := step (p := 3) (m := 339) (by decide +kernel) (by decide) phi339 (by decide +kernel)
theorem phi2036 : Nat.totient 2036 = 1016 := step (p := 2) (m := 1018) (by decide +kernel) (by decide) phi1018 (by decide +kernel)
theorem cell1019 : Covered 1019 1020 := singleton (i := 1019) (by rw [show 2*1019 = 2038 by decide, phi2038]; decide +kernel)
theorem cell1021 : Covered 1021 1022 := singleton (i := 1021) (by rw [show 2*1021 = 2042 by decide, phi2042]; decide +kernel)
theorem phi1023 : Nat.totient 1023 = 600 := step (p := 3) (m := 341) (by decide +kernel) (by decide) phi341 (by decide +kernel)
theorem phi1025 : Nat.totient 1025 = 800 := step (p := 5) (m := 205) (by decide +kernel) (by decide) phi205 (by decide +kernel)
end GoldbachEnergy
