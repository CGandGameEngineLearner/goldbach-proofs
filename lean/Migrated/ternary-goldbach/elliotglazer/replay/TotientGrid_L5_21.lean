import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_13
import TotientGrid_L4_26
import TotientGrid_L4_27
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell366 : Covered 366 367 := singleton (i := 366) (by rw [show 2*366 = 732 by decide, phi732]; decide +kernel)
theorem cell369 : Covered 369 370 := singleton (i := 369) (by rw [show 2*369 = 738 by decide, phi738]; decide +kernel)
theorem cell370 : Covered 370 371 := singleton (i := 370) (by rw [show 2*370 = 740 by decide, phi740]; decide +kernel)
theorem phi744 : Nat.totient 744 = 240 := step (p := 2) (m := 372) (by decide +kernel) (by decide) phi372 (by decide +kernel)
theorem cell374 : Covered 374 375 := singleton (i := 374) (by rw [show 2*374 = 748 by decide, phi748]; decide +kernel)
theorem phi750 : Nat.totient 750 = 200 := step (p := 2) (m := 375) (by decide +kernel) (by decide) phi375 (by decide +kernel)
theorem phi752 : Nat.totient 752 = 368 := step (p := 2) (m := 376) (by decide +kernel) (by decide) phi376 (by decide +kernel)
theorem phi760 : Nat.totient 760 = 288 := step (p := 2) (m := 380) (by decide +kernel) (by decide) phi380 (by decide +kernel)
end GoldbachEnergy
