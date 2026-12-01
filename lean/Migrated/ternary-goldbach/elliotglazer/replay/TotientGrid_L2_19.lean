import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_10
import TotientGrid_L1_2
import TotientGrid_L1_4
import TotientGrid_L1_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi381 : Nat.totient 381 = 252 := step (p := 3) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem phi766 : Nat.totient 766 = 382 := step (p := 2) (m := 383) (by decide +kernel) (by decide) phi383 (by decide +kernel)
theorem phi778 : Nat.totient 778 = 388 := step (p := 2) (m := 389) (by decide +kernel) (by decide) phi389 (by decide +kernel)
theorem phi391 : Nat.totient 391 = 352 := step (p := 17) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
theorem phi393 : Nat.totient 393 = 260 := step (p := 3) (m := 131) (by decide +kernel) (by decide) phi131 (by decide +kernel)
theorem phi395 : Nat.totient 395 = 312 := step (p := 5) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi794 : Nat.totient 794 = 396 := step (p := 2) (m := 397) (by decide +kernel) (by decide) phi397 (by decide +kernel)
theorem phi802 : Nat.totient 802 = 400 := step (p := 2) (m := 401) (by decide +kernel) (by decide) phi401 (by decide +kernel)
end GoldbachEnergy
