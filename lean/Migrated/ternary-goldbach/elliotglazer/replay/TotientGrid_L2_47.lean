import Totient
import TotientGrid_L0_0
import TotientGrid_L1_2
import TotientGrid_L1_21
import TotientGrid_L1_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1011 : Nat.totient 1011 = 672 := step (p := 3) (m := 337) (by decide +kernel) (by decide) phi337 (by decide +kernel)
theorem phi2026 : Nat.totient 2026 = 1012 := step (p := 2) (m := 1013) (by decide +kernel) (by decide) phi1013 (by decide +kernel)
theorem phi2038 : Nat.totient 2038 = 1018 := step (p := 2) (m := 1019) (by decide +kernel) (by decide) phi1019 (by decide +kernel)
theorem phi2042 : Nat.totient 2042 = 1020 := step (p := 2) (m := 1021) (by decide +kernel) (by decide) phi1021 (by decide +kernel)
theorem phi1027 : Nat.totient 1027 = 936 := step (p := 13) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi2062 : Nat.totient 2062 = 1030 := step (p := 2) (m := 1031) (by decide +kernel) (by decide) phi1031 (by decide +kernel)
theorem phi2066 : Nat.totient 2066 = 1032 := step (p := 2) (m := 1033) (by decide +kernel) (by decide) phi1033 (by decide +kernel)
theorem phi1037 : Nat.totient 1037 = 960 := step (p := 17) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
end GoldbachEnergy
