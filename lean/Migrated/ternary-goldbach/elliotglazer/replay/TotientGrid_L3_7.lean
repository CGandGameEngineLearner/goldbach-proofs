import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_2
import TotientGrid_L2_4
import TotientGrid_L2_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi174 : Nat.totient 174 = 56 := step (p := 2) (m := 87) (by decide +kernel) (by decide) phi87 (by decide +kernel)
theorem cell89 : Covered 89 90 := singleton (i := 89) (by rw [show 2*89 = 178 by decide, phi178]; decide +kernel)
theorem phi182 : Nat.totient 182 = 72 := step (p := 2) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem phi186 : Nat.totient 186 = 60 := step (p := 2) (m := 93) (by decide +kernel) (by decide) phi93 (by decide +kernel)
theorem phi188 : Nat.totient 188 = 92 := step (p := 2) (m := 94) (by decide +kernel) (by decide) phi94 (by decide +kernel)
theorem phi190 : Nat.totient 190 = 72 := step (p := 2) (m := 95) (by decide +kernel) (by decide) phi95 (by decide +kernel)
theorem cell97 : Covered 97 98 := singleton (i := 97) (by rw [show 2*97 = 194 by decide, phi194]; decide +kernel)
theorem phi99 : Nat.totient 99 = 60 := step (p := 3) (m := 33) (by decide +kernel) (by decide) phi33 (by decide +kernel)
end GoldbachEnergy
