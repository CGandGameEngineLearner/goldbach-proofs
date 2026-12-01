import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi991 : Nat.totient 991 = 990 := step (p := 991) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi997 : Nat.totient 997 = 996 := step (p := 997) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1009 : Nat.totient 1009 = 1008 := step (p := 1009) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1013 : Nat.totient 1013 = 1012 := step (p := 1013) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1019 : Nat.totient 1019 = 1018 := step (p := 1019) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1021 : Nat.totient 1021 = 1020 := step (p := 1021) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1031 : Nat.totient 1031 = 1030 := step (p := 1031) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1033 : Nat.totient 1033 = 1032 := step (p := 1033) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
