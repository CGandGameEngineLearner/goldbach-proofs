import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi607 : Nat.totient 607 = 606 := step (p := 607) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi613 : Nat.totient 613 = 612 := step (p := 613) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi617 : Nat.totient 617 = 616 := step (p := 617) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi619 : Nat.totient 619 = 618 := step (p := 619) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi631 : Nat.totient 631 = 630 := step (p := 631) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi641 : Nat.totient 641 = 640 := step (p := 641) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi643 : Nat.totient 643 = 642 := step (p := 643) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi647 : Nat.totient 647 = 646 := step (p := 647) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
