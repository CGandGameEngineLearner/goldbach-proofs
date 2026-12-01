import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi563 : Nat.totient 563 = 562 := step (p := 563) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi569 : Nat.totient 569 = 568 := step (p := 569) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi571 : Nat.totient 571 = 570 := step (p := 571) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi577 : Nat.totient 577 = 576 := step (p := 577) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi587 : Nat.totient 587 = 586 := step (p := 587) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi593 : Nat.totient 593 = 592 := step (p := 593) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi599 : Nat.totient 599 = 598 := step (p := 599) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi601 : Nat.totient 601 = 600 := step (p := 601) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
