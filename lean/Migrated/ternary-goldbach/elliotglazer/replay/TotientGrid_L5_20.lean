import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_12
import TotientGrid_L4_13
import TotientGrid_L4_25
import TotientGrid_L4_26
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi696 : Nat.totient 696 = 224 := step (p := 2) (m := 348) (by decide +kernel) (by decide) phi348 (by decide +kernel)
theorem phi700 : Nat.totient 700 = 240 := step (p := 2) (m := 350) (by decide +kernel) (by decide) phi350 (by decide +kernel)
theorem phi702 : Nat.totient 702 = 216 := step (p := 2) (m := 351) (by decide +kernel) (by decide) phi351 (by decide +kernel)
theorem cell354 : Covered 354 355 := singleton (i := 354) (by rw [show 2*354 = 708 by decide, phi708]; decide +kernel)
theorem cell356 : Covered 356 357 := singleton (i := 356) (by rw [show 2*356 = 712 by decide, phi712]; decide +kernel)
theorem cell357 : Covered 357 358 := singleton (i := 357) (by rw [show 2*357 = 714 by decide, phi714]; decide +kernel)
theorem cell363 : Covered 363 364 := singleton (i := 363) (by rw [show 2*363 = 726 by decide, phi726]; decide +kernel)
theorem phi728 : Nat.totient 728 = 288 := step (p := 2) (m := 364) (by decide +kernel) (by decide) phi364 (by decide +kernel)
end GoldbachEnergy
