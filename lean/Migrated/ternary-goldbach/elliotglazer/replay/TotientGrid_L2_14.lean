import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_3
import TotientGrid_L1_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi542 : Nat.totient 542 = 270 := step (p := 2) (m := 271) (by decide +kernel) (by decide) phi271 (by decide +kernel)
theorem phi554 : Nat.totient 554 = 276 := step (p := 2) (m := 277) (by decide +kernel) (by decide) phi277 (by decide +kernel)
theorem phi562 : Nat.totient 562 = 280 := step (p := 2) (m := 281) (by decide +kernel) (by decide) phi281 (by decide +kernel)
theorem phi566 : Nat.totient 566 = 282 := step (p := 2) (m := 283) (by decide +kernel) (by decide) phi283 (by decide +kernel)
theorem phi287 : Nat.totient 287 = 240 := step (p := 7) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi289 : Nat.totient 289 = 272 := step (p := 17) (m := 17) (by decide +kernel) (by decide) phi17 (by decide +kernel)
theorem phi291 : Nat.totient 291 = 192 := step (p := 3) (m := 97) (by decide +kernel) (by decide) phi97 (by decide +kernel)
theorem phi586 : Nat.totient 586 = 292 := step (p := 2) (m := 293) (by decide +kernel) (by decide) phi293 (by decide +kernel)
end GoldbachEnergy
