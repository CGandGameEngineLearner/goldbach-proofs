import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_14
import TotientGrid_L4_29
import TotientGrid_L4_30
import TotientGrid_L4_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell404 : Covered 404 405 := singleton (i := 404) (by rw [show 2*404 = 808 by decide, phi808]; decide +kernel)
theorem phi405 : Nat.totient 405 = 216 := step (p := 3) (m := 135) (by decide +kernel) (by decide) phi135 (by decide +kernel)
theorem cell406 : Covered 406 407 := singleton (i := 406) (by rw [show 2*406 = 812 by decide, phi812]; decide +kernel)
theorem cell410 : Covered 410 411 := singleton (i := 410) (by rw [show 2*410 = 820 by decide, phi820]; decide +kernel)
theorem cell412 : Covered 412 413 := singleton (i := 412) (by rw [show 2*412 = 824 by decide, phi824]; decide +kernel)
theorem phi828 : Nat.totient 828 = 264 := step (p := 2) (m := 414) (by decide +kernel) (by decide) phi414 (by decide +kernel)
theorem cell418 : Covered 418 419 := singleton (i := 418) (by rw [show 2*418 = 836 by decide, phi836]; decide +kernel)
theorem cell423 : Covered 423 424 := singleton (i := 423) (by rw [show 2*423 = 846 by decide, phi846]; decide +kernel)
end GoldbachEnergy
