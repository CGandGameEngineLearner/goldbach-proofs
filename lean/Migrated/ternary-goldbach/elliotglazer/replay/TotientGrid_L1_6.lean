import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi211 : Nat.totient 211 = 210 := step (p := 211) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi223 : Nat.totient 223 = 222 := step (p := 223) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi227 : Nat.totient 227 = 226 := step (p := 227) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi229 : Nat.totient 229 = 228 := step (p := 229) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi233 : Nat.totient 233 = 232 := step (p := 233) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi239 : Nat.totient 239 = 238 := step (p := 239) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi241 : Nat.totient 241 = 240 := step (p := 241) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi251 : Nat.totient 251 = 250 := step (p := 251) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
