import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_16
import TotientGrid_L4_17
import TotientGrid_L4_34
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi944 : Nat.totient 944 = 464 := step (p := 2) (m := 472) (by decide +kernel) (by decide) phi472 (by decide +kernel)
theorem cell474 : Covered 474 475 := singleton (i := 474) (by rw [show 2*474 = 948 by decide, phi948]; decide +kernel)
theorem cell475 : Covered 475 476 := singleton (i := 475) (by rw [show 2*475 = 950 by decide, phi950]; decide +kernel)
theorem phi952 : Nat.totient 952 = 384 := step (p := 2) (m := 476) (by decide +kernel) (by decide) phi476 (by decide +kernel)
theorem cell477 : Covered 477 478 := singleton (i := 477) (by rw [show 2*477 = 954 by decide, phi954]; decide +kernel)
theorem cell483 : Covered 483 484 := singleton (i := 483) (by rw [show 2*483 = 966 by decide, phi966]; decide +kernel)
theorem phi968 : Nat.totient 968 = 440 := step (p := 2) (m := 484) (by decide +kernel) (by decide) phi484 (by decide +kernel)
theorem phi976 : Nat.totient 976 = 480 := step (p := 2) (m := 488) (by decide +kernel) (by decide) phi488 (by decide +kernel)
end GoldbachEnergy
