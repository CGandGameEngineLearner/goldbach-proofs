import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_52
import TotientGrid_L4_52
import TotientGrid_L4_53
import TotientGrid_L6_16
import TotientGrid_L6_34
import TotientGrid_L6_35
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell728 : Covered 728 729 := singleton (i := 728) (by rw [show 2*728 = 1456 by decide, phi1456]; decide +kernel)
theorem phi1458 : Nat.totient 1458 = 486 := step (p := 2) (m := 729) (by decide +kernel) (by decide) phi729 (by decide +kernel)
theorem grid732x734 : Covered 732 734 := pair cell732 cell733
theorem phi1472 : Nat.totient 1472 = 704 := step (p := 2) (m := 736) (by decide +kernel) (by decide) phi736 (by decide +kernel)
theorem grid737x739 : Covered 737 739 := pair cell737 cell738
theorem grid739x741 : Covered 739 741 := pair cell739 cell740
theorem cell744 : Covered 744 745 := singleton (i := 744) (by rw [show 2*744 = 1488 by decide, phi1488]; decide +kernel)
theorem grid748x750 : Covered 748 750 := pair cell748 cell749
end GoldbachEnergy
