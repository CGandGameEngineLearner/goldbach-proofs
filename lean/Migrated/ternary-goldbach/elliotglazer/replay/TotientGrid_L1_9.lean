import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi353 : Nat.totient 353 = 352 := step (p := 353) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi359 : Nat.totient 359 = 358 := step (p := 359) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi367 : Nat.totient 367 = 366 := step (p := 367) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi373 : Nat.totient 373 = 372 := step (p := 373) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi379 : Nat.totient 379 = 378 := step (p := 379) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi383 : Nat.totient 383 = 382 := step (p := 383) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi389 : Nat.totient 389 = 388 := step (p := 389) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi397 : Nat.totient 397 = 396 := step (p := 397) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
