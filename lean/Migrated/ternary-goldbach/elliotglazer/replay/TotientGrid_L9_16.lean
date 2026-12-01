import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_63
import TotientGrid_L4_64
import TotientGrid_L7_29
import TotientGrid_L7_30
import TotientGrid_L8_11
import TotientGrid_L8_22
import TotientGrid_L8_23
import TotientGrid_L8_24
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid846x850 : Covered 846 850 := pair grid846x848 grid848x850
theorem grid855x864 : Covered 855 864 := pair grid855x859 grid859x864
theorem phi1728 : Nat.totient 1728 = 576 := step (p := 2) (m := 864) (by decide +kernel) (by decide) phi864 (by decide +kernel)
theorem grid869x874 : Covered 869 874 := pair grid869x871 grid871x874
theorem grid880x883 : Covered 880 883 := pair cell880 grid881x883
theorem grid889x892 : Covered 889 892 := pair cell889 grid890x892
theorem phi1792 : Nat.totient 1792 = 768 := step (p := 2) (m := 896) (by decide +kernel) (by decide) phi896 (by decide +kernel)
theorem grid899x901 : Covered 899 901 := pair cell899 cell900
end GoldbachEnergy
