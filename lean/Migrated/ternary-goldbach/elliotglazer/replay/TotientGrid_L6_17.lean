import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_27
import TotientGrid_L4_28
import TotientGrid_L5_10
import TotientGrid_L5_11
import TotientGrid_L5_21
import TotientGrid_L5_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell376 : Covered 376 377 := singleton (i := 376) (by rw [show 2*376 = 752 by decide, phi752]; decide +kernel)
theorem phi756 : Nat.totient 756 = 216 := step (p := 2) (m := 378) (by decide +kernel) (by decide) phi378 (by decide +kernel)
theorem cell380 : Covered 380 381 := singleton (i := 380) (by rw [show 2*380 = 760 by decide, phi760]; decide +kernel)
theorem grid386x388 : Covered 386 388 := pair cell386 cell387
theorem cell390 : Covered 390 391 := singleton (i := 390) (by rw [show 2*390 = 780 by decide, phi780]; decide +kernel)
theorem phi784 : Nat.totient 784 = 336 := step (p := 2) (m := 392) (by decide +kernel) (by decide) phi392 (by decide +kernel)
theorem phi792 : Nat.totient 792 = 240 := step (p := 2) (m := 396) (by decide +kernel) (by decide) phi396 (by decide +kernel)
theorem grid398x400 : Covered 398 400 := pair cell398 cell399
end GoldbachEnergy
