import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_21
import TotientGrid_L2_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell439 : Covered 439 440 := singleton (i := 439) (by rw [show 2*439 = 878 by decide, phi878]; decide +kernel)
theorem cell443 : Covered 443 444 := singleton (i := 443) (by rw [show 2*443 = 886 by decide, phi886]; decide +kernel)
theorem phi890 : Nat.totient 890 = 352 := step (p := 2) (m := 445) (by decide +kernel) (by decide) phi445 (by decide +kernel)
theorem phi892 : Nat.totient 892 = 444 := step (p := 2) (m := 446) (by decide +kernel) (by decide) phi446 (by decide +kernel)
theorem phi894 : Nat.totient 894 = 296 := step (p := 2) (m := 447) (by decide +kernel) (by decide) phi447 (by decide +kernel)
theorem cell449 : Covered 449 450 := singleton (i := 449) (by rw [show 2*449 = 898 by decide, phi898]; decide +kernel)
theorem phi902 : Nat.totient 902 = 400 := step (p := 2) (m := 451) (by decide +kernel) (by decide) phi451 (by decide +kernel)
theorem phi906 : Nat.totient 906 = 300 := step (p := 2) (m := 453) (by decide +kernel) (by decide) phi453 (by decide +kernel)
end GoldbachEnergy
