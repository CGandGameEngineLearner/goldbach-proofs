import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_45
import TotientGrid_L3_46
import TotientGrid_L4_45
import TotientGrid_L5_17
import TotientGrid_L5_36
import TotientGrid_L5_37
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid628x630 : Covered 628 630 := pair cell628 cell629
theorem phi1260 : Nat.totient 1260 = 288 := step (p := 2) (m := 630) (by decide +kernel) (by decide) phi630 (by decide +kernel)
theorem cell632 : Covered 632 633 := singleton (i := 632) (by rw [show 2*632 = 1264 by decide, phi1264]; decide +kernel)
theorem cell636 : Covered 636 637 := singleton (i := 636) (by rw [show 2*636 = 1272 by decide, phi1272]; decide +kernel)
theorem grid637x639 : Covered 637 639 := pair cell637 cell638
theorem grid641x643 : Covered 641 643 := pair cell641 cell642
theorem cell644 : Covered 644 645 := singleton (i := 644) (by rw [show 2*644 = 1288 by decide, phi1288]; decide +kernel)
theorem grid646x648 : Covered 646 648 := pair cell646 cell647
end GoldbachEnergy
