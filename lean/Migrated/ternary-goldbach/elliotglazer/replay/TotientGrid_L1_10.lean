import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi401 : Nat.totient 401 = 400 := step (p := 401) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi409 : Nat.totient 409 = 408 := step (p := 409) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi419 : Nat.totient 419 = 418 := step (p := 419) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi421 : Nat.totient 421 = 420 := step (p := 421) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi431 : Nat.totient 431 = 430 := step (p := 431) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi433 : Nat.totient 433 = 432 := step (p := 433) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi439 : Nat.totient 439 = 438 := step (p := 439) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi443 : Nat.totient 443 = 442 := step (p := 443) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
