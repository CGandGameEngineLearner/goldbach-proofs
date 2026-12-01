import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_16
import TotientGrid_L2_31
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell659 : Covered 659 660 := singleton (i := 659) (by rw [show 2*659 = 1318 by decide, phi1318]; decide +kernel)
theorem cell661 : Covered 661 662 := singleton (i := 661) (by rw [show 2*661 = 1322 by decide, phi1322]; decide +kernel)
theorem phi1324 : Nat.totient 1324 = 660 := step (p := 2) (m := 662) (by decide +kernel) (by decide) phi662 (by decide +kernel)
theorem phi663 : Nat.totient 663 = 384 := step (p := 3) (m := 221) (by decide +kernel) (by decide) phi221 (by decide +kernel)
theorem phi665 : Nat.totient 665 = 432 := step (p := 5) (m := 133) (by decide +kernel) (by decide) phi133 (by decide +kernel)
theorem phi1334 : Nat.totient 1334 = 616 := step (p := 2) (m := 667) (by decide +kernel) (by decide) phi667 (by decide +kernel)
theorem phi1338 : Nat.totient 1338 = 444 := step (p := 2) (m := 669) (by decide +kernel) (by decide) phi669 (by decide +kernel)
theorem phi1342 : Nat.totient 1342 = 600 := step (p := 2) (m := 671) (by decide +kernel) (by decide) phi671 (by decide +kernel)
end GoldbachEnergy
