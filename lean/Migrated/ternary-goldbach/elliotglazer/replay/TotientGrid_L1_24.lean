import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1153 : Nat.totient 1153 = 1152 := step (p := 1153) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi1163 : Nat.totient 1163 = 1162 := step (p := 1163) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
