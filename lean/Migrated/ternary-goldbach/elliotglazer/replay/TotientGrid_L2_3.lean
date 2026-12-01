import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L1_1
import TotientGrid_L1_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi51 : Nat.totient 51 = 32 := step (p := 3) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi106 : Nat.totient 106 = 52 := step (p := 2) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi55 : Nat.totient 55 = 40 := step (p := 5) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi57 : Nat.totient 57 = 36 := step (p := 3) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi118 : Nat.totient 118 = 58 := step (p := 2) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi122 : Nat.totient 122 = 60 := step (p := 2) (m := 61) (by decide +kernel) (by decide) phi61 (by decide +kernel)
theorem phi65 : Nat.totient 65 = 48 := step (p := 5) (m := 13) (by decide +kernel) (by decide) phi13 (by decide +kernel)
theorem phi134 : Nat.totient 134 = 66 := step (p := 2) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
end GoldbachEnergy
