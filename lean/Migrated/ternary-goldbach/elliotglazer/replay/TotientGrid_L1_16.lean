import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi709 : Nat.totient 709 = 708 := step (p := 709) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi719 : Nat.totient 719 = 718 := step (p := 719) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi727 : Nat.totient 727 = 726 := step (p := 727) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi733 : Nat.totient 733 = 732 := step (p := 733) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi739 : Nat.totient 739 = 738 := step (p := 739) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi743 : Nat.totient 743 = 742 := step (p := 743) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi751 : Nat.totient 751 = 750 := step (p := 751) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi757 : Nat.totient 757 = 756 := step (p := 757) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
