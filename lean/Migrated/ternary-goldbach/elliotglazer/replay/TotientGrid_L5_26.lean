import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_33
import TotientGrid_L3_34
import TotientGrid_L4_16
import TotientGrid_L4_33
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell455 : Covered 455 456 := singleton (i := 455) (by rw [show 2*455 = 910 by decide, phi910]; decide +kernel)
theorem grid457x459 : Covered 457 459 := pair cell457 cell458
theorem phi918 : Nat.totient 918 = 288 := step (p := 2) (m := 459) (by decide +kernel) (by decide) phi459 (by decide +kernel)
theorem phi920 : Nat.totient 920 = 352 := step (p := 2) (m := 460) (by decide +kernel) (by decide) phi460 (by decide +kernel)
theorem phi924 : Nat.totient 924 = 240 := step (p := 2) (m := 462) (by decide +kernel) (by decide) phi462 (by decide +kernel)
theorem cell465 : Covered 465 466 := singleton (i := 465) (by rw [show 2*465 = 930 by decide, phi930]; decide +kernel)
theorem grid466x468 : Covered 466 468 := pair cell466 cell467
theorem cell470 : Covered 470 471 := singleton (i := 470) (by rw [show 2*470 = 940 by decide, phi940]; decide +kernel)
end GoldbachEnergy
