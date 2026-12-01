import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_18
import TotientGrid_L1_2
import TotientGrid_L1_5
import TotientGrid_L1_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi849 : Nat.totient 849 = 564 := step (p := 3) (m := 283) (by decide +kernel) (by decide) phi283 (by decide +kernel)
theorem phi851 : Nat.totient 851 = 792 := step (p := 23) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi1706 : Nat.totient 1706 = 852 := step (p := 2) (m := 853) (by decide +kernel) (by decide) phi853 (by decide +kernel)
theorem phi1714 : Nat.totient 1714 = 856 := step (p := 2) (m := 857) (by decide +kernel) (by decide) phi857 (by decide +kernel)
theorem phi1718 : Nat.totient 1718 = 858 := step (p := 2) (m := 859) (by decide +kernel) (by decide) phi859 (by decide +kernel)
theorem phi1726 : Nat.totient 1726 = 862 := step (p := 2) (m := 863) (by decide +kernel) (by decide) phi863 (by decide +kernel)
theorem phi865 : Nat.totient 865 = 688 := step (p := 5) (m := 173) (by decide +kernel) (by decide) phi173 (by decide +kernel)
theorem phi869 : Nat.totient 869 = 780 := step (p := 11) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
end GoldbachEnergy
