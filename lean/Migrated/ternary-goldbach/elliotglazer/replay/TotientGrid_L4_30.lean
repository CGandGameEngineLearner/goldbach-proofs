import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_16
import TotientGrid_L3_30
import TotientGrid_L3_31
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell417 : Covered 417 418 := singleton (i := 417) (by rw [show 2*417 = 834 by decide, phi834]; decide +kernel)
theorem phi836 : Nat.totient 836 = 360 := step (p := 2) (m := 418) (by decide +kernel) (by decide) phi418 (by decide +kernel)
theorem cell422 : Covered 422 423 := singleton (i := 422) (by rw [show 2*422 = 844 by decide, phi844]; decide +kernel)
theorem phi846 : Nat.totient 846 = 276 := step (p := 2) (m := 423) (by decide +kernel) (by decide) phi423 (by decide +kernel)
theorem phi850 : Nat.totient 850 = 320 := step (p := 2) (m := 425) (by decide +kernel) (by decide) phi425 (by decide +kernel)
theorem phi852 : Nat.totient 852 = 280 := step (p := 2) (m := 426) (by decide +kernel) (by decide) phi426 (by decide +kernel)
theorem cell427 : Covered 427 428 := singleton (i := 427) (by rw [show 2*427 = 854 by decide, phi854]; decide +kernel)
theorem phi856 : Nat.totient 856 = 424 := step (p := 2) (m := 428) (by decide +kernel) (by decide) phi428 (by decide +kernel)
end GoldbachEnergy
