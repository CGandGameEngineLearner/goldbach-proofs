import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_16
import TotientGrid_L2_45
import TotientGrid_L2_46
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell983 : Covered 983 984 := singleton (i := 983) (by rw [show 2*983 = 1966 by decide, phi1966]; decide +kernel)
theorem phi1970 : Nat.totient 1970 = 784 := step (p := 2) (m := 985) (by decide +kernel) (by decide) phi985 (by decide +kernel)
theorem phi987 : Nat.totient 987 = 552 := step (p := 3) (m := 329) (by decide +kernel) (by decide) phi329 (by decide +kernel)
theorem phi1978 : Nat.totient 1978 = 924 := step (p := 2) (m := 989) (by decide +kernel) (by decide) phi989 (by decide +kernel)
theorem cell991 : Covered 991 992 := singleton (i := 991) (by rw [show 2*991 = 1982 by decide, phi1982]; decide +kernel)
theorem phi1986 : Nat.totient 1986 = 660 := step (p := 2) (m := 993) (by decide +kernel) (by decide) phi993 (by decide +kernel)
theorem phi1990 : Nat.totient 1990 = 792 := step (p := 2) (m := 995) (by decide +kernel) (by decide) phi995 (by decide +kernel)
theorem cell997 : Covered 997 998 := singleton (i := 997) (by rw [show 2*997 = 1994 by decide, phi1994]; decide +kernel)
end GoldbachEnergy
