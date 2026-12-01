import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_15
import TotientGrid_L2_16
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi618 : Nat.totient 618 = 204 := step (p := 2) (m := 309) (by decide +kernel) (by decide) phi309 (by decide +kernel)
theorem cell311 : Covered 311 312 := singleton (i := 311) (by rw [show 2*311 = 622 by decide, phi622]; decide +kernel)
theorem cell313 : Covered 313 314 := singleton (i := 313) (by rw [show 2*313 = 626 by decide, phi626]; decide +kernel)
theorem phi628 : Nat.totient 628 = 312 := step (p := 2) (m := 314) (by decide +kernel) (by decide) phi314 (by decide +kernel)
theorem cell317 : Covered 317 318 := singleton (i := 317) (by rw [show 2*317 = 634 by decide, phi634]; decide +kernel)
theorem phi638 : Nat.totient 638 = 280 := step (p := 2) (m := 319) (by decide +kernel) (by decide) phi319 (by decide +kernel)
theorem phi642 : Nat.totient 642 = 212 := step (p := 2) (m := 321) (by decide +kernel) (by decide) phi321 (by decide +kernel)
theorem phi646 : Nat.totient 646 = 288 := step (p := 2) (m := 323) (by decide +kernel) (by decide) phi323 (by decide +kernel)
end GoldbachEnergy
