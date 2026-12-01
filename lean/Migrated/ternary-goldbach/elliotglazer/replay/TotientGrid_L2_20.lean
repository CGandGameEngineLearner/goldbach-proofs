import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_10
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi403 : Nat.totient 403 = 360 := step (p := 13) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi407 : Nat.totient 407 = 360 := step (p := 11) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi818 : Nat.totient 818 = 408 := step (p := 2) (m := 409) (by decide +kernel) (by decide) phi409 (by decide +kernel)
theorem phi411 : Nat.totient 411 = 272 := step (p := 3) (m := 137) (by decide +kernel) (by decide) phi137 (by decide +kernel)
theorem phi413 : Nat.totient 413 = 348 := step (p := 7) (m := 59) (by decide +kernel) (by decide) phi59 (by decide +kernel)
theorem phi415 : Nat.totient 415 = 328 := step (p := 5) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi417 : Nat.totient 417 = 276 := step (p := 3) (m := 139) (by decide +kernel) (by decide) phi139 (by decide +kernel)
theorem phi838 : Nat.totient 838 = 418 := step (p := 2) (m := 419) (by decide +kernel) (by decide) phi419 (by decide +kernel)
end GoldbachEnergy
