import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_3
import TotientGrid_L2_5
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell181 : Covered 181 182 := singleton (i := 181) (by rw [show 2*181 = 362 by decide, phi362]; decide +kernel)
theorem phi366 : Nat.totient 366 = 120 := step (p := 2) (m := 183) (by decide +kernel) (by decide) phi183 (by decide +kernel)
theorem phi370 : Nat.totient 370 = 144 := step (p := 2) (m := 185) (by decide +kernel) (by decide) phi185 (by decide +kernel)
theorem phi374 : Nat.totient 374 = 160 := step (p := 2) (m := 187) (by decide +kernel) (by decide) phi187 (by decide +kernel)
theorem cell191 : Covered 191 192 := singleton (i := 191) (by rw [show 2*191 = 382 by decide, phi382]; decide +kernel)
theorem cell193 : Covered 193 194 := singleton (i := 193) (by rw [show 2*193 = 386 by decide, phi386]; decide +kernel)
theorem phi388 : Nat.totient 388 = 192 := step (p := 2) (m := 194) (by decide +kernel) (by decide) phi194 (by decide +kernel)
theorem phi195 : Nat.totient 195 = 96 := step (p := 3) (m := 65) (by decide +kernel) (by decide) phi65 (by decide +kernel)
end GoldbachEnergy
