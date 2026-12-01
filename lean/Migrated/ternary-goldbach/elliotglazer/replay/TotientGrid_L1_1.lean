import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi17 : Nat.totient 17 = 16 := step (p := 17) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi19 : Nat.totient 19 = 18 := step (p := 19) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi23 : Nat.totient 23 = 22 := step (p := 23) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi29 : Nat.totient 29 = 28 := step (p := 29) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi31 : Nat.totient 31 = 30 := step (p := 31) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi37 : Nat.totient 37 = 36 := step (p := 37) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi41 : Nat.totient 41 = 40 := step (p := 41) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi43 : Nat.totient 43 = 42 := step (p := 43) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
