import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_17
import TotientGrid_L4_35
import TotientGrid_L4_36
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi980 : Nat.totient 980 = 336 := step (p := 2) (m := 490) (by decide +kernel) (by decide) phi490 (by decide +kernel)
theorem phi984 : Nat.totient 984 = 320 := step (p := 2) (m := 492) (by decide +kernel) (by decide) phi492 (by decide +kernel)
theorem cell494 : Covered 494 495 := singleton (i := 494) (by rw [show 2*494 = 988 by decide, phi988]; decide +kernel)
theorem phi990 : Nat.totient 990 = 240 := step (p := 2) (m := 495) (by decide +kernel) (by decide) phi495 (by decide +kernel)
theorem cell498 : Covered 498 499 := singleton (i := 498) (by rw [show 2*498 = 996 by decide, phi996]; decide +kernel)
theorem cell506 : Covered 506 507 := singleton (i := 506) (by rw [show 2*506 = 1012 by decide, phi1012]; decide +kernel)
theorem cell507 : Covered 507 508 := singleton (i := 507) (by rw [show 2*507 = 1014 by decide, phi1014]; decide +kernel)
theorem cell508 : Covered 508 509 := singleton (i := 508) (by rw [show 2*508 = 1016 by decide, phi1016]; decide +kernel)
end GoldbachEnergy
