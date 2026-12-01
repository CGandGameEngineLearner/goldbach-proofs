import Totient
import TotientGrid_L0_0
import TotientGrid_L1_20
import TotientGrid_L1_3
import TotientGrid_L1_4
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi965 : Nat.totient 965 = 768 := step (p := 5) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
theorem phi1934 : Nat.totient 1934 = 966 := step (p := 2) (m := 967) (by decide +kernel) (by decide) phi967 (by decide +kernel)
theorem phi1942 : Nat.totient 1942 = 970 := step (p := 2) (m := 971) (by decide +kernel) (by decide) phi971 (by decide +kernel)
theorem phi973 : Nat.totient 973 = 828 := step (p := 7) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi1954 : Nat.totient 1954 = 976 := step (p := 2) (m := 977) (by decide +kernel) (by decide) phi977 (by decide +kernel)
theorem phi979 : Nat.totient 979 = 880 := step (p := 11) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi1966 : Nat.totient 1966 = 982 := step (p := 2) (m := 983) (by decide +kernel) (by decide) phi983 (by decide +kernel)
theorem phi985 : Nat.totient 985 = 784 := step (p := 5) (m := 197) (by decide +kernel) (by decide) phi197 (by decide +kernel)
end GoldbachEnergy
