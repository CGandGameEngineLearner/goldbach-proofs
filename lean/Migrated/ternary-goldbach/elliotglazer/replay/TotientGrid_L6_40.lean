import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_60
import TotientGrid_L5_48
import TotientGrid_L5_49
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell850 : Covered 850 851 := singleton (i := 850) (by rw [show 2*850 = 1700 by decide, phi1700]; decide +kernel)
theorem cell852 : Covered 852 853 := singleton (i := 852) (by rw [show 2*852 = 1704 by decide, phi1704]; decide +kernel)
theorem grid853x855 : Covered 853 855 := pair cell853 cell854
theorem cell855 : Covered 855 856 := singleton (i := 855) (by rw [show 2*855 = 1710 by decide, phi1710]; decide +kernel)
theorem cell856 : Covered 856 857 := singleton (i := 856) (by rw [show 2*856 = 1712 by decide, phi1712]; decide +kernel)
theorem cell858 : Covered 858 859 := singleton (i := 858) (by rw [show 2*858 = 1716 by decide, phi1716]; decide +kernel)
theorem cell860 : Covered 860 861 := singleton (i := 860) (by rw [show 2*860 = 1720 by decide, phi1720]; decide +kernel)
theorem grid861x864 : Covered 861 864 := pair cell861 grid862x864
end GoldbachEnergy
