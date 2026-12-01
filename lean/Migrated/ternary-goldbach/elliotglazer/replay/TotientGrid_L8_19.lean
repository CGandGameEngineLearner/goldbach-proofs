import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_53
import TotientGrid_L5_41
import TotientGrid_L6_35
import TotientGrid_L7_12
import TotientGrid_L7_24
import TotientGrid_L7_25
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid713x718 : Covered 713 718 := pair grid713x715 grid715x718
theorem phi1440 : Nat.totient 1440 = 384 := step (p := 2) (m := 720) (by decide +kernel) (by decide) phi720 (by decide +kernel)
theorem grid725x728 : Covered 725 728 := pair cell725 grid726x728
theorem cell729 : Covered 729 730 := singleton (i := 729) (by rw [show 2*729 = 1458 by decide, phi1458]; decide +kernel)
theorem cell736 : Covered 736 737 := singleton (i := 736) (by rw [show 2*736 = 1472 by decide, phi1472]; decide +kernel)
theorem grid737x741 : Covered 737 741 := pair grid737x739 grid739x741
theorem grid744x746 : Covered 744 746 := pair cell744 cell745
theorem grid746x750 : Covered 746 750 := pair grid746x748 grid748x750
end GoldbachEnergy
