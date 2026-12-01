import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi823 : Nat.totient 823 = 822 := step (p := 823) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi827 : Nat.totient 827 = 826 := step (p := 827) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi829 : Nat.totient 829 = 828 := step (p := 829) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi839 : Nat.totient 839 = 838 := step (p := 839) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi853 : Nat.totient 853 = 852 := step (p := 853) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi857 : Nat.totient 857 = 856 := step (p := 857) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi859 : Nat.totient 859 = 858 := step (p := 859) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi863 : Nat.totient 863 = 862 := step (p := 863) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
