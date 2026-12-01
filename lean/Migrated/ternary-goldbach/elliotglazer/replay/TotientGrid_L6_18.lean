import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_30
import TotientGrid_L4_28
import TotientGrid_L4_29
import TotientGrid_L5_11
import TotientGrid_L5_22
import TotientGrid_L5_23
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid402x404 : Covered 402 404 := pair cell402 cell403
theorem phi810 : Nat.totient 810 = 216 := step (p := 2) (m := 405) (by decide +kernel) (by decide) phi405 (by decide +kernel)
theorem phi816 : Nat.totient 816 = 256 := step (p := 2) (m := 408) (by decide +kernel) (by decide) phi408 (by decide +kernel)
theorem grid409x411 : Covered 409 411 := pair cell409 cell410
theorem grid411x413 : Covered 411 413 := pair cell411 cell412
theorem cell414 : Covered 414 415 := singleton (i := 414) (by rw [show 2*414 = 828 by decide, phi828]; decide +kernel)
theorem grid418x420 : Covered 418 420 := pair cell418 cell419
theorem phi840 : Nat.totient 840 = 192 := step (p := 2) (m := 420) (by decide +kernel) (by decide) phi420 (by decide +kernel)
end GoldbachEnergy
