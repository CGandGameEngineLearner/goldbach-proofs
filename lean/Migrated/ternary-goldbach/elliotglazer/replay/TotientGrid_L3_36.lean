import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_13
import TotientGrid_L2_24
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi994 : Nat.totient 994 = 420 := step (p := 2) (m := 497) (by decide +kernel) (by decide) phi497 (by decide +kernel)
theorem cell499 : Covered 499 500 := singleton (i := 499) (by rw [show 2*499 = 998 by decide, phi998]; decide +kernel)
theorem phi1002 : Nat.totient 1002 = 332 := step (p := 2) (m := 501) (by decide +kernel) (by decide) phi501 (by decide +kernel)
theorem phi1004 : Nat.totient 1004 = 500 := step (p := 2) (m := 502) (by decide +kernel) (by decide) phi502 (by decide +kernel)
theorem cell503 : Covered 503 504 := singleton (i := 503) (by rw [show 2*503 = 1006 by decide, phi1006]; decide +kernel)
theorem phi1010 : Nat.totient 1010 = 400 := step (p := 2) (m := 505) (by decide +kernel) (by decide) phi505 (by decide +kernel)
theorem phi507 : Nat.totient 507 = 312 := step (p := 3) (m := 169) (by decide +kernel) (by decide) phi169 (by decide +kernel)
theorem cell509 : Covered 509 510 := singleton (i := 509) (by rw [show 2*509 = 1018 by decide, phi1018]; decide +kernel)
end GoldbachEnergy
