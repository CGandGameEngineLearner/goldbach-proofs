import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_12
import TotientGrid_L2_23
import TotientGrid_L2_24
import TotientGrid_L2_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi962 : Nat.totient 962 = 432 := step (p := 2) (m := 481) (by decide +kernel) (by decide) phi481 (by decide +kernel)
theorem phi964 : Nat.totient 964 = 480 := step (p := 2) (m := 482) (by decide +kernel) (by decide) phi482 (by decide +kernel)
theorem phi483 : Nat.totient 483 = 264 := step (p := 3) (m := 161) (by decide +kernel) (by decide) phi161 (by decide +kernel)
theorem phi970 : Nat.totient 970 = 384 := step (p := 2) (m := 485) (by decide +kernel) (by decide) phi485 (by decide +kernel)
theorem cell487 : Covered 487 488 := singleton (i := 487) (by rw [show 2*487 = 974 by decide, phi974]; decide +kernel)
theorem phi978 : Nat.totient 978 = 324 := step (p := 2) (m := 489) (by decide +kernel) (by decide) phi489 (by decide +kernel)
theorem cell491 : Covered 491 492 := singleton (i := 491) (by rw [show 2*491 = 982 by decide, phi982]; decide +kernel)
theorem phi986 : Nat.totient 986 = 448 := step (p := 2) (m := 493) (by decide +kernel) (by decide) phi493 (by decide +kernel)
end GoldbachEnergy
