import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi307 : Nat.totient 307 = 306 := step (p := 307) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi311 : Nat.totient 311 = 310 := step (p := 311) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi313 : Nat.totient 313 = 312 := step (p := 313) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi317 : Nat.totient 317 = 316 := step (p := 317) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi331 : Nat.totient 331 = 330 := step (p := 331) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi337 : Nat.totient 337 = 336 := step (p := 337) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi347 : Nat.totient 347 = 346 := step (p := 347) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi349 : Nat.totient 349 = 348 := step (p := 349) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
