import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_17
import TotientGrid_L2_32
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell673 : Covered 673 674 := singleton (i := 673) (by rw [show 2*673 = 1346 by decide, phi1346]; decide +kernel)
theorem phi1348 : Nat.totient 1348 = 672 := step (p := 2) (m := 674) (by decide +kernel) (by decide) phi674 (by decide +kernel)
theorem cell677 : Covered 677 678 := singleton (i := 677) (by rw [show 2*677 = 1354 by decide, phi1354]; decide +kernel)
theorem phi1358 : Nat.totient 1358 = 576 := step (p := 2) (m := 679) (by decide +kernel) (by decide) phi679 (by decide +kernel)
theorem phi1362 : Nat.totient 1362 = 452 := step (p := 2) (m := 681) (by decide +kernel) (by decide) phi681 (by decide +kernel)
theorem cell683 : Covered 683 684 := singleton (i := 683) (by rw [show 2*683 = 1366 by decide, phi1366]; decide +kernel)
theorem phi1370 : Nat.totient 1370 = 544 := step (p := 2) (m := 685) (by decide +kernel) (by decide) phi685 (by decide +kernel)
theorem phi1374 : Nat.totient 1374 = 456 := step (p := 2) (m := 687) (by decide +kernel) (by decide) phi687 (by decide +kernel)
end GoldbachEnergy
