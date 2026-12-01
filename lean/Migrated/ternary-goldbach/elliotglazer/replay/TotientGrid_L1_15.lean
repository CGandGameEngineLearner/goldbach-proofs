import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi653 : Nat.totient 653 = 652 := step (p := 653) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi659 : Nat.totient 659 = 658 := step (p := 659) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi661 : Nat.totient 661 = 660 := step (p := 661) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi673 : Nat.totient 673 = 672 := step (p := 673) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi677 : Nat.totient 677 = 676 := step (p := 677) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi683 : Nat.totient 683 = 682 := step (p := 683) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi691 : Nat.totient 691 = 690 := step (p := 691) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi701 : Nat.totient 701 = 700 := step (p := 701) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
