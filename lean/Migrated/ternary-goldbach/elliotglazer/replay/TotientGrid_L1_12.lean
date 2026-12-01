import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi499 : Nat.totient 499 = 498 := step (p := 499) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi503 : Nat.totient 503 = 502 := step (p := 503) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi509 : Nat.totient 509 = 508 := step (p := 509) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi521 : Nat.totient 521 = 520 := step (p := 521) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi523 : Nat.totient 523 = 522 := step (p := 523) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi541 : Nat.totient 541 = 540 := step (p := 541) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi547 : Nat.totient 547 = 546 := step (p := 547) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi557 : Nat.totient 557 = 556 := step (p := 557) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
