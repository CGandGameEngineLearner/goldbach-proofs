import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_12
import TotientGrid_L2_22
import TotientGrid_L2_5
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi908 : Nat.totient 908 = 452 := step (p := 2) (m := 454) (by decide +kernel) (by decide) phi454 (by decide +kernel)
theorem phi455 : Nat.totient 455 = 288 := step (p := 5) (m := 91) (by decide +kernel) (by decide) phi91 (by decide +kernel)
theorem cell457 : Covered 457 458 := singleton (i := 457) (by rw [show 2*457 = 914 by decide, phi914]; decide +kernel)
theorem phi916 : Nat.totient 916 = 456 := step (p := 2) (m := 458) (by decide +kernel) (by decide) phi458 (by decide +kernel)
theorem cell461 : Covered 461 462 := singleton (i := 461) (by rw [show 2*461 = 922 by decide, phi922]; decide +kernel)
theorem cell463 : Covered 463 464 := singleton (i := 463) (by rw [show 2*463 = 926 by decide, phi926]; decide +kernel)
theorem phi465 : Nat.totient 465 = 240 := step (p := 3) (m := 155) (by decide +kernel) (by decide) phi155 (by decide +kernel)
theorem phi932 : Nat.totient 932 = 464 := step (p := 2) (m := 466) (by decide +kernel) (by decide) phi466 (by decide +kernel)
end GoldbachEnergy
