import Totient
import TotientGrid_L0_0
import TotientGrid_L10_14
import TotientGrid_L12_7
import TotientGrid_L14_2
import TotientGrid_L15_1
import TotientGrid_L15_2
import TotientGrid_L1_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid764x801 : Covered 764 801 := pair grid764x782 grid782x801
theorem grid801x874 : Covered 801 874 := pair grid801x837 grid837x874
theorem grid874x947 : Covered 874 947 := pair grid874x910 grid910x947
theorem grid947x1020 : Covered 947 1020 := pair grid947x983 grid983x1020
theorem grid1020x1038 : Covered 1020 1038 := pair grid1020x1029 grid1029x1038
theorem grid1129x1166 : Covered 1129 1166 := pair grid1129x1147 grid1147x1166
end GoldbachEnergy
