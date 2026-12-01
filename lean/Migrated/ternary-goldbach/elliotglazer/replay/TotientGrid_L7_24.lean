import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_51
import TotientGrid_L4_50
import TotientGrid_L4_51
import TotientGrid_L5_40
import TotientGrid_L6_32
import TotientGrid_L6_33
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell696 : Covered 696 697 := singleton (i := 696) (by rw [show 2*696 = 1392 by decide, phi1392]; decide +kernel)
theorem cell700 : Covered 700 701 := singleton (i := 700) (by rw [show 2*700 = 1400 by decide, phi1400]; decide +kernel)
theorem cell702 : Covered 702 703 := singleton (i := 702) (by rw [show 2*702 = 1404 by decide, phi1404]; decide +kernel)
theorem grid707x709 : Covered 707 709 := pair cell707 cell708
theorem grid711x713 : Covered 711 713 := pair cell711 cell712
theorem grid713x715 : Covered 713 715 := pair cell713 cell714
theorem grid715x718 : Covered 715 718 := pair cell715 grid716x718
theorem grid726x728 : Covered 726 728 := pair cell726 cell727
end GoldbachEnergy
