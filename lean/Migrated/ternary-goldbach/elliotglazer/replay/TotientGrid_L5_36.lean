import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_22
import TotientGrid_L4_23
import TotientGrid_L4_45
import TotientGrid_L4_46
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell628 : Covered 628 629 := singleton (i := 628) (by rw [show 2*628 = 1256 by decide, phi1256]; decide +kernel)
theorem phi1264 : Nat.totient 1264 = 624 := step (p := 2) (m := 632) (by decide +kernel) (by decide) phi632 (by decide +kernel)
theorem phi1272 : Nat.totient 1272 = 416 := step (p := 2) (m := 636) (by decide +kernel) (by decide) phi636 (by decide +kernel)
theorem cell637 : Covered 637 638 := singleton (i := 637) (by rw [show 2*637 = 1274 by decide, phi1274]; decide +kernel)
theorem cell638 : Covered 638 639 := singleton (i := 638) (by rw [show 2*638 = 1276 by decide, phi1276]; decide +kernel)
theorem cell639 : Covered 639 640 := singleton (i := 639) (by rw [show 2*639 = 1278 by decide, phi1278]; decide +kernel)
theorem cell642 : Covered 642 643 := singleton (i := 642) (by rw [show 2*642 = 1284 by decide, phi1284]; decide +kernel)
theorem phi1288 : Nat.totient 1288 = 528 := step (p := 2) (m := 644) (by decide +kernel) (by decide) phi644 (by decide +kernel)
end GoldbachEnergy
