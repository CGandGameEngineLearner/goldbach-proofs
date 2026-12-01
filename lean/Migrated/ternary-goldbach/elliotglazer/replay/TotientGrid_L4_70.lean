import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_24
import TotientGrid_L3_35
import TotientGrid_L3_68
import TotientGrid_L3_69
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi975 : Nat.totient 975 = 480 := step (p := 3) (m := 325) (by decide +kernel) (by decide) phi325 (by decide +kernel)
theorem phi1956 : Nat.totient 1956 = 648 := step (p := 2) (m := 978) (by decide +kernel) (by decide) phi978 (by decide +kernel)
theorem cell979 : Covered 979 980 := singleton (i := 979) (by rw [show 2*979 = 1958 by decide, phi1958]; decide +kernel)
theorem phi1962 : Nat.totient 1962 = 648 := step (p := 2) (m := 981) (by decide +kernel) (by decide) phi981 (by decide +kernel)
theorem cell982 : Covered 982 983 := singleton (i := 982) (by rw [show 2*982 = 1964 by decide, phi1964]; decide +kernel)
theorem cell985 : Covered 985 986 := singleton (i := 985) (by rw [show 2*985 = 1970 by decide, phi1970]; decide +kernel)
theorem phi1972 : Nat.totient 1972 = 896 := step (p := 2) (m := 986) (by decide +kernel) (by decide) phi986 (by decide +kernel)
theorem phi1974 : Nat.totient 1974 = 552 := step (p := 2) (m := 987) (by decide +kernel) (by decide) phi987 (by decide +kernel)
end GoldbachEnergy
