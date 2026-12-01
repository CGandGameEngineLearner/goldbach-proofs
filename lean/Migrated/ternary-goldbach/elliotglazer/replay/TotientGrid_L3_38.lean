import Totient
import TotientGrid_L0_0
import TotientGrid_L2_13
import TotientGrid_L2_25
import TotientGrid_L2_26
import TotientGrid_L2_4
import TotientGrid_L2_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1054 : Nat.totient 1054 = 480 := step (p := 2) (m := 527) (by decide +kernel) (by decide) phi527 (by decide +kernel)
theorem phi1058 : Nat.totient 1058 = 506 := step (p := 2) (m := 529) (by decide +kernel) (by decide) phi529 (by decide +kernel)
theorem phi531 : Nat.totient 531 = 348 := step (p := 3) (m := 177) (by decide +kernel) (by decide) phi177 (by decide +kernel)
theorem phi1066 : Nat.totient 1066 = 480 := step (p := 2) (m := 533) (by decide +kernel) (by decide) phi533 (by decide +kernel)
theorem phi1070 : Nat.totient 1070 = 424 := step (p := 2) (m := 535) (by decide +kernel) (by decide) phi535 (by decide +kernel)
theorem phi1074 : Nat.totient 1074 = 356 := step (p := 2) (m := 537) (by decide +kernel) (by decide) phi537 (by decide +kernel)
theorem phi1076 : Nat.totient 1076 = 536 := step (p := 2) (m := 538) (by decide +kernel) (by decide) phi538 (by decide +kernel)
theorem phi539 : Nat.totient 539 = 420 := step (p := 7) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
end GoldbachEnergy
