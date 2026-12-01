import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L6_32
import TotientGrid_L6_33
import TotientGrid_L7_23
import TotientGrid_L7_25
import TotientGrid_L8_18
import TotientGrid_L8_19
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid686x691 : Covered 686 691 := pair grid686x688 grid688x691
theorem grid695x700 : Covered 695 700 := pair grid695x697 grid697x700
theorem grid700x704 : Covered 700 704 := pair grid700x702 grid702x704
theorem cell704 : Covered 704 705 := singleton (i := 704) (by rw [show 2*704 = 1408 by decide, phi1408]; decide +kernel)
theorem grid709x718 : Covered 709 718 := pair grid709x713 grid713x718
theorem cell720 : Covered 720 721 := singleton (i := 720) (by rw [show 2*720 = 1440 by decide, phi1440]; decide +kernel)
theorem grid723x728 : Covered 723 728 := pair grid723x725 grid725x728
theorem grid728x730 : Covered 728 730 := pair cell728 cell729
end GoldbachEnergy
