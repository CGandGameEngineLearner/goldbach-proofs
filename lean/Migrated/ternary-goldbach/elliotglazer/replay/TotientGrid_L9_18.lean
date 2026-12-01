import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L6_46
import TotientGrid_L7_33
import TotientGrid_L7_34
import TotientGrid_L8_12
import TotientGrid_L8_25
import TotientGrid_L8_26
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid944x947 : Covered 944 947 := pair cell944 grid945x947
theorem grid951x956 : Covered 951 956 := pair grid951x953 grid953x956
theorem phi1920 : Nat.totient 1920 = 512 := step (p := 2) (m := 960) (by decide +kernel) (by decide) phi960 (by decide +kernel)
theorem grid965x969 : Covered 965 969 := pair grid965x967 grid967x969
theorem cell972 : Covered 972 973 := singleton (i := 972) (by rw [show 2*972 = 1944 by decide, phi1944]; decide +kernel)
theorem grid974x978 : Covered 974 978 := pair grid974x976 grid976x978
theorem grid978x983 : Covered 978 983 := pair grid978x980 grid980x983
theorem grid983x987 : Covered 983 987 := pair grid983x985 grid985x987
end GoldbachEnergy
