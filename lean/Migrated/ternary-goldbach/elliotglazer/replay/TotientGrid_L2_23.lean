import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_11
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi469 : Nat.totient 469 = 396 := step (p := 7) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi471 : Nat.totient 471 = 312 := step (p := 3) (m := 157) (by decide +kernel) (by decide) phi157 (by decide +kernel)
theorem phi473 : Nat.totient 473 = 420 := step (p := 11) (m := 43) (by decide +kernel) (by decide) phi43 (by decide +kernel)
theorem phi958 : Nat.totient 958 = 478 := step (p := 2) (m := 479) (by decide +kernel) (by decide) phi479 (by decide +kernel)
theorem phi481 : Nat.totient 481 = 432 := step (p := 13) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi485 : Nat.totient 485 = 384 := step (p := 5) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi974 : Nat.totient 974 = 486 := step (p := 2) (m := 487) (by decide +kernel) (by decide) phi487 (by decide +kernel)
theorem phi489 : Nat.totient 489 = 324 := step (p := 3) (m := 163) (by decide +kernel) (by decide) phi163 (by decide +kernel)
end GoldbachEnergy
