import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi718 : Nat.totient 718 = 358 := step (p := 2) (m := 359) (by decide +kernel) (by decide) phi359 (by decide +kernel)
theorem phi361 : Nat.totient 361 = 342 := step (p := 19) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi365 : Nat.totient 365 = 288 := step (p := 5) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi734 : Nat.totient 734 = 366 := step (p := 2) (m := 367) (by decide +kernel) (by decide) phi367 (by decide +kernel)
theorem phi371 : Nat.totient 371 = 312 := step (p := 7) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi746 : Nat.totient 746 = 372 := step (p := 2) (m := 373) (by decide +kernel) (by decide) phi373 (by decide +kernel)
theorem phi377 : Nat.totient 377 = 336 := step (p := 13) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi758 : Nat.totient 758 = 378 := step (p := 2) (m := 379) (by decide +kernel) (by decide) phi379 (by decide +kernel)
end GoldbachEnergy
