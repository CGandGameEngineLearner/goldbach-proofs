import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_50
import TotientGrid_L4_51
import TotientGrid_L4_52
import TotientGrid_L5_40
import TotientGrid_L5_41
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell708 : Covered 708 709 := singleton (i := 708) (by rw [show 2*708 = 1416 by decide, phi1416]; decide +kernel)
theorem grid709x711 : Covered 709 711 := pair cell709 cell710
theorem cell712 : Covered 712 713 := singleton (i := 712) (by rw [show 2*712 = 1424 by decide, phi1424]; decide +kernel)
theorem cell714 : Covered 714 715 := singleton (i := 714) (by rw [show 2*714 = 1428 by decide, phi1428]; decide +kernel)
theorem grid716x718 : Covered 716 718 := pair cell716 cell717
theorem grid721x723 : Covered 721 723 := pair cell721 cell722
theorem grid723x725 : Covered 723 725 := pair cell723 cell724
theorem cell726 : Covered 726 727 := singleton (i := 726) (by rw [show 2*726 = 1452 by decide, phi1452]; decide +kernel)
end GoldbachEnergy
