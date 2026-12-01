import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_61
import TotientGrid_L4_62
import TotientGrid_L6_40
import TotientGrid_L6_41
import TotientGrid_L7_30
import TotientGrid_L7_31
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid855x859 : Covered 855 859 := pair grid855x857 grid857x859
theorem grid859x864 : Covered 859 864 := pair grid859x861 grid861x864
theorem grid866x869 : Covered 866 869 := pair cell866 grid867x869
theorem grid871x874 : Covered 871 874 := pair cell871 grid872x874
theorem grid874x878 : Covered 874 878 := pair grid874x876 grid876x878
theorem cell880 : Covered 880 881 := singleton (i := 880) (by rw [show 2*880 = 1760 by decide, phi1760]; decide +kernel)
theorem grid881x883 : Covered 881 883 := pair cell881 cell882
theorem grid883x887 : Covered 883 887 := pair grid883x885 grid885x887
end GoldbachEnergy
