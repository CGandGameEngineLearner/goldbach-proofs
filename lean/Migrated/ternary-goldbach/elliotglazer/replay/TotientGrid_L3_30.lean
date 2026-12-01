import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_20
import TotientGrid_L2_21
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell409 : Covered 409 410 := singleton (i := 409) (by rw [show 2*409 = 818 by decide, phi818]; decide +kernel)
theorem phi822 : Nat.totient 822 = 272 := step (p := 2) (m := 411) (by decide +kernel) (by decide) phi411 (by decide +kernel)
theorem phi826 : Nat.totient 826 = 348 := step (p := 2) (m := 413) (by decide +kernel) (by decide) phi413 (by decide +kernel)
theorem phi830 : Nat.totient 830 = 328 := step (p := 2) (m := 415) (by decide +kernel) (by decide) phi415 (by decide +kernel)
theorem phi834 : Nat.totient 834 = 276 := step (p := 2) (m := 417) (by decide +kernel) (by decide) phi417 (by decide +kernel)
theorem cell419 : Covered 419 420 := singleton (i := 419) (by rw [show 2*419 = 838 by decide, phi838]; decide +kernel)
theorem cell421 : Covered 421 422 := singleton (i := 421) (by rw [show 2*421 = 842 by decide, phi842]; decide +kernel)
theorem phi844 : Nat.totient 844 = 420 := step (p := 2) (m := 422) (by decide +kernel) (by decide) phi422 (by decide +kernel)
end GoldbachEnergy
