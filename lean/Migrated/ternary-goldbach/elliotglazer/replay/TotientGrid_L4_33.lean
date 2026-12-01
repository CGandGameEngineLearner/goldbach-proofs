import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_11
import TotientGrid_L3_17
import TotientGrid_L3_33
import TotientGrid_L3_34
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi910 : Nat.totient 910 = 288 := step (p := 2) (m := 455) (by decide +kernel) (by decide) phi455 (by decide +kernel)
theorem cell458 : Covered 458 459 := singleton (i := 458) (by rw [show 2*458 = 916 by decide, phi916]; decide +kernel)
theorem phi459 : Nat.totient 459 = 288 := step (p := 3) (m := 153) (by decide +kernel) (by decide) phi153 (by decide +kernel)
theorem phi930 : Nat.totient 930 = 240 := step (p := 2) (m := 465) (by decide +kernel) (by decide) phi465 (by decide +kernel)
theorem cell466 : Covered 466 467 := singleton (i := 466) (by rw [show 2*466 = 932 by decide, phi932]; decide +kernel)
theorem cell469 : Covered 469 470 := singleton (i := 469) (by rw [show 2*469 = 938 by decide, phi938]; decide +kernel)
theorem phi940 : Nat.totient 940 = 368 := step (p := 2) (m := 470) (by decide +kernel) (by decide) phi470 (by decide +kernel)
theorem cell471 : Covered 471 472 := singleton (i := 471) (by rw [show 2*471 = 942 by decide, phi942]; decide +kernel)
end GoldbachEnergy
