import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi761 : Nat.totient 761 = 760 := step (p := 761) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi769 : Nat.totient 769 = 768 := step (p := 769) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi773 : Nat.totient 773 = 772 := step (p := 773) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi787 : Nat.totient 787 = 786 := step (p := 787) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi797 : Nat.totient 797 = 796 := step (p := 797) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi809 : Nat.totient 809 = 808 := step (p := 809) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi811 : Nat.totient 811 = 810 := step (p := 811) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi821 : Nat.totient 821 = 820 := step (p := 821) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
