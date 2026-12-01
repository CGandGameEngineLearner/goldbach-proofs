import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_34
import TotientGrid_L5_13
import TotientGrid_L5_27
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi928 : Nat.totient 928 = 448 := step (p := 2) (m := 464) (by decide +kernel) (by decide) phi464 (by decide +kernel)
theorem phi936 : Nat.totient 936 = 288 := step (p := 2) (m := 468) (by decide +kernel) (by decide) phi468 (by decide +kernel)
theorem cell472 : Covered 472 473 := singleton (i := 472) (by rw [show 2*472 = 944 by decide, phi944]; decide +kernel)
theorem grid473x475 : Covered 473 475 := pair cell473 cell474
theorem cell476 : Covered 476 477 := singleton (i := 476) (by rw [show 2*476 = 952 by decide, phi952]; decide +kernel)
theorem grid477x479 : Covered 477 479 := pair cell477 cell478
theorem grid482x484 : Covered 482 484 := pair cell482 cell483
theorem cell484 : Covered 484 485 := singleton (i := 484) (by rw [show 2*484 = 968 by decide, phi968]; decide +kernel)
end GoldbachEnergy
