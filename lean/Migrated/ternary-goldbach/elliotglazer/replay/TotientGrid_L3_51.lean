import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_18
import TotientGrid_L2_34
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1434 : Nat.totient 1434 = 476 := step (p := 2) (m := 717) (by decide +kernel) (by decide) phi717 (by decide +kernel)
theorem phi1436 : Nat.totient 1436 = 716 := step (p := 2) (m := 718) (by decide +kernel) (by decide) phi718 (by decide +kernel)
theorem cell719 : Covered 719 720 := singleton (i := 719) (by rw [show 2*719 = 1438 by decide, phi1438]; decide +kernel)
theorem phi1442 : Nat.totient 1442 = 612 := step (p := 2) (m := 721) (by decide +kernel) (by decide) phi721 (by decide +kernel)
theorem phi1446 : Nat.totient 1446 = 480 := step (p := 2) (m := 723) (by decide +kernel) (by decide) phi723 (by decide +kernel)
theorem phi725 : Nat.totient 725 = 560 := step (p := 5) (m := 145) (by decide +kernel) (by decide) phi145 (by decide +kernel)
theorem cell727 : Covered 727 728 := singleton (i := 727) (by rw [show 2*727 = 1454 by decide, phi1454]; decide +kernel)
theorem phi1462 : Nat.totient 1462 = 672 := step (p := 2) (m := 731) (by decide +kernel) (by decide) phi731 (by decide +kernel)
end GoldbachEnergy
