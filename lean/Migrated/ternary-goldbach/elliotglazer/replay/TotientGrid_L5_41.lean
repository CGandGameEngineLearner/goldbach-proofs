import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_51
import TotientGrid_L4_26
import TotientGrid_L4_51
import TotientGrid_L4_52
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid718x720 : Covered 718 720 := pair cell718 cell719
theorem cell722 : Covered 722 723 := singleton (i := 722) (by rw [show 2*722 = 1444 by decide, phi1444]; decide +kernel)
theorem cell724 : Covered 724 725 := singleton (i := 724) (by rw [show 2*724 = 1448 by decide, phi1448]; decide +kernel)
theorem cell725 : Covered 725 726 := singleton (i := 725) (by rw [show 2*725 = 1450 by decide, phi1450]; decide +kernel)
theorem phi1452 : Nat.totient 1452 = 440 := step (p := 2) (m := 726) (by decide +kernel) (by decide) phi726 (by decide +kernel)
theorem cell730 : Covered 730 731 := singleton (i := 730) (by rw [show 2*730 = 1460 by decide, phi1460]; decide +kernel)
theorem phi1464 : Nat.totient 1464 = 480 := step (p := 2) (m := 732) (by decide +kernel) (by decide) phi732 (by decide +kernel)
theorem phi1470 : Nat.totient 1470 = 336 := step (p := 2) (m := 735) (by decide +kernel) (by decide) phi735 (by decide +kernel)
end GoldbachEnergy
