import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_73
import TotientGrid_L5_29
import TotientGrid_L5_57
import TotientGrid_L5_58
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell1016 : Covered 1016 1017 := singleton (i := 1016) (by rw [show 2*1016 = 2032 by decide, phi2032]; decide +kernel)
theorem grid1017x1020 : Covered 1017 1020 := pair cell1017 grid1018x1020
theorem phi2040 : Nat.totient 2040 = 512 := step (p := 2) (m := 1020) (by decide +kernel) (by decide) phi1020 (by decide +kernel)
theorem grid1022x1024 : Covered 1022 1024 := pair cell1022 cell1023
theorem phi2052 : Nat.totient 2052 = 648 := step (p := 2) (m := 1026) (by decide +kernel) (by decide) phi1026 (by decide +kernel)
theorem grid1027x1029 : Covered 1027 1029 := pair cell1027 cell1028
theorem cell1029 : Covered 1029 1030 := singleton (i := 1029) (by rw [show 2*1029 = 2058 by decide, phi2058]; decide +kernel)
theorem phi2064 : Nat.totient 2064 = 672 := step (p := 2) (m := 1032) (by decide +kernel) (by decide) phi1032 (by decide +kernel)
end GoldbachEnergy
