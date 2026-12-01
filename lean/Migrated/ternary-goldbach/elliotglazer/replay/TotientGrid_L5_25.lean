import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_16
import TotientGrid_L4_31
import TotientGrid_L4_32
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell436 : Covered 436 437 := singleton (i := 436) (by rw [show 2*436 = 872 by decide, phi872]; decide +kernel)
theorem cell438 : Covered 438 439 := singleton (i := 438) (by rw [show 2*438 = 876 by decide, phi876]; decide +kernel)
theorem phi882 : Nat.totient 882 = 252 := step (p := 2) (m := 441) (by decide +kernel) (by decide) phi441 (by decide +kernel)
theorem cell442 : Covered 442 443 := singleton (i := 442) (by rw [show 2*442 = 884 by decide, phi884]; decide +kernel)
theorem phi888 : Nat.totient 888 = 288 := step (p := 2) (m := 444) (by decide +kernel) (by decide) phi444 (by decide +kernel)
theorem grid446x448 : Covered 446 448 := pair cell446 cell447
theorem cell452 : Covered 452 453 := singleton (i := 452) (by rw [show 2*452 = 904 by decide, phi904]; decide +kernel)
theorem grid453x455 : Covered 453 455 := pair cell453 cell454
end GoldbachEnergy
