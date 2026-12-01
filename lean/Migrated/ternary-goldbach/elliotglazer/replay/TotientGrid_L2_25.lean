import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_12
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi511 : Nat.totient 511 = 432 := step (p := 7) (m := 73) (by decide +kernel) (by decide) phi73 (by decide +kernel)
theorem phi515 : Nat.totient 515 = 408 := step (p := 5) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
theorem phi517 : Nat.totient 517 = 460 := step (p := 11) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi519 : Nat.totient 519 = 344 := step (p := 3) (m := 173) (by decide +kernel) (by decide) phi173 (by decide +kernel)
theorem phi1042 : Nat.totient 1042 = 520 := step (p := 2) (m := 521) (by decide +kernel) (by decide) phi521 (by decide +kernel)
theorem phi1046 : Nat.totient 1046 = 522 := step (p := 2) (m := 523) (by decide +kernel) (by decide) phi523 (by decide +kernel)
theorem phi527 : Nat.totient 527 = 480 := step (p := 17) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi529 : Nat.totient 529 = 506 := step (p := 23) (m := 23) (by decide +kernel) (by decide) phi23 (by decide +kernel)
end GoldbachEnergy
