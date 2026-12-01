import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_8
import TotientGrid_L1_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi335 : Nat.totient 335 = 264 := step (p := 5) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi674 : Nat.totient 674 = 336 := step (p := 2) (m := 337) (by decide +kernel) (by decide) phi337 (by decide +kernel)
theorem phi339 : Nat.totient 339 = 224 := step (p := 3) (m := 113) (by decide +kernel) (by decide) phi113 (by decide +kernel)
theorem phi341 : Nat.totient 341 = 300 := step (p := 11) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi694 : Nat.totient 694 = 346 := step (p := 2) (m := 347) (by decide +kernel) (by decide) phi347 (by decide +kernel)
theorem phi698 : Nat.totient 698 = 348 := step (p := 2) (m := 349) (by decide +kernel) (by decide) phi349 (by decide +kernel)
theorem phi706 : Nat.totient 706 = 352 := step (p := 2) (m := 353) (by decide +kernel) (by decide) phi353 (by decide +kernel)
theorem phi355 : Nat.totient 355 = 280 := step (p := 5) (m := 71) (by decide +kernel) (by decide) phi71 (by decide +kernel)
end GoldbachEnergy
