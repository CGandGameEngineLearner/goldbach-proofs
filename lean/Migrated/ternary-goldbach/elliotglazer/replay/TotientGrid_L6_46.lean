import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_70
import TotientGrid_L4_71
import TotientGrid_L5_28
import TotientGrid_L5_55
import TotientGrid_L5_56
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid978x980 : Covered 978 980 := pair cell978 cell979
theorem phi1960 : Nat.totient 1960 = 672 := step (p := 2) (m := 980) (by decide +kernel) (by decide) phi980 (by decide +kernel)
theorem grid981x983 : Covered 981 983 := pair cell981 cell982
theorem phi1968 : Nat.totient 1968 = 640 := step (p := 2) (m := 984) (by decide +kernel) (by decide) phi984 (by decide +kernel)
theorem grid985x987 : Covered 985 987 := pair cell985 cell986
theorem cell988 : Covered 988 989 := singleton (i := 988) (by rw [show 2*988 = 1976 by decide, phi1976]; decide +kernel)
theorem phi1980 : Nat.totient 1980 = 480 := step (p := 2) (m := 990) (by decide +kernel) (by decide) phi990 (by decide +kernel)
theorem grid994x996 : Covered 994 996 := pair cell994 cell995
end GoldbachEnergy
