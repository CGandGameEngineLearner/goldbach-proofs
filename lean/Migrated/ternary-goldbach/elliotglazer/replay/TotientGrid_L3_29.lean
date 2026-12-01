import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_10
import TotientGrid_L2_19
import TotientGrid_L2_20
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi788 : Nat.totient 788 = 392 := step (p := 2) (m := 394) (by decide +kernel) (by decide) phi394 (by decide +kernel)
theorem phi790 : Nat.totient 790 = 312 := step (p := 2) (m := 395) (by decide +kernel) (by decide) phi395 (by decide +kernel)
theorem cell397 : Covered 397 398 := singleton (i := 397) (by rw [show 2*397 = 794 by decide, phi794]; decide +kernel)
theorem phi796 : Nat.totient 796 = 396 := step (p := 2) (m := 398) (by decide +kernel) (by decide) phi398 (by decide +kernel)
theorem phi399 : Nat.totient 399 = 216 := step (p := 3) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem cell401 : Covered 401 402 := singleton (i := 401) (by rw [show 2*401 = 802 by decide, phi802]; decide +kernel)
theorem phi806 : Nat.totient 806 = 360 := step (p := 2) (m := 403) (by decide +kernel) (by decide) phi403 (by decide +kernel)
theorem phi814 : Nat.totient 814 = 360 := step (p := 2) (m := 407) (by decide +kernel) (by decide) phi407 (by decide +kernel)
end GoldbachEnergy
