import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi127 : Nat.totient 127 = 126 := step (p := 127) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi131 : Nat.totient 131 = 130 := step (p := 131) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi137 : Nat.totient 137 = 136 := step (p := 137) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi139 : Nat.totient 139 = 138 := step (p := 139) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi149 : Nat.totient 149 = 148 := step (p := 149) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi151 : Nat.totient 151 = 150 := step (p := 151) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi157 : Nat.totient 157 = 156 := step (p := 157) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi163 : Nat.totient 163 = 162 := step (p := 163) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
