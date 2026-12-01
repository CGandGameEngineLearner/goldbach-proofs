import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_67
import TotientGrid_L3_68
import TotientGrid_L3_69
import TotientGrid_L6_46
import TotientGrid_L7_16
import TotientGrid_L7_34
import TotientGrid_L7_35
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid967x969 : Covered 967 969 := pair cell967 cell968
theorem phi1944 : Nat.totient 1944 = 648 := step (p := 2) (m := 972) (by decide +kernel) (by decide) phi972 (by decide +kernel)
theorem grid976x978 : Covered 976 978 := pair cell976 cell977
theorem grid980x983 : Covered 980 983 := pair cell980 grid981x983
theorem grid983x985 : Covered 983 985 := pair cell983 cell984
theorem grid990x992 : Covered 990 992 := pair cell990 cell991
theorem cell992 : Covered 992 993 := singleton (i := 992) (by rw [show 2*992 = 1984 by decide, phi1984]; decide +kernel)
theorem cell1000 : Covered 1000 1001 := singleton (i := 1000) (by rw [show 2*1000 = 2000 by decide, phi2000]; decide +kernel)
end GoldbachEnergy
