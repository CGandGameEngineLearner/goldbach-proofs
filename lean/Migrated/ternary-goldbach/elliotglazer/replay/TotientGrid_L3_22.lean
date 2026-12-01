import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_15
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi590 : Nat.totient 590 = 232 := step (p := 2) (m := 295) (by decide +kernel) (by decide) phi295 (by decide +kernel)
theorem phi596 : Nat.totient 596 = 296 := step (p := 2) (m := 298) (by decide +kernel) (by decide) phi298 (by decide +kernel)
theorem phi598 : Nat.totient 598 = 264 := step (p := 2) (m := 299) (by decide +kernel) (by decide) phi299 (by decide +kernel)
theorem phi602 : Nat.totient 602 = 252 := step (p := 2) (m := 301) (by decide +kernel) (by decide) phi301 (by decide +kernel)
theorem phi604 : Nat.totient 604 = 300 := step (p := 2) (m := 302) (by decide +kernel) (by decide) phi302 (by decide +kernel)
theorem phi606 : Nat.totient 606 = 200 := step (p := 2) (m := 303) (by decide +kernel) (by decide) phi303 (by decide +kernel)
theorem phi610 : Nat.totient 610 = 240 := step (p := 2) (m := 305) (by decide +kernel) (by decide) phi305 (by decide +kernel)
theorem cell307 : Covered 307 308 := singleton (i := 307) (by rw [show 2*307 = 614 by decide, phi614]; decide +kernel)
end GoldbachEnergy
