import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_19
import TotientGrid_L3_20
import TotientGrid_L3_38
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell529 : Covered 529 530 := singleton (i := 529) (by rw [show 2*529 = 1058 by decide, phi1058]; decide +kernel)
theorem phi1060 : Nat.totient 1060 = 416 := step (p := 2) (m := 530) (by decide +kernel) (by decide) phi530 (by decide +kernel)
theorem phi1062 : Nat.totient 1062 = 348 := step (p := 2) (m := 531) (by decide +kernel) (by decide) phi531 (by decide +kernel)
theorem cell533 : Covered 533 534 := singleton (i := 533) (by rw [show 2*533 = 1066 by decide, phi1066]; decide +kernel)
theorem phi1068 : Nat.totient 1068 = 352 := step (p := 2) (m := 534) (by decide +kernel) (by decide) phi534 (by decide +kernel)
theorem cell535 : Covered 535 536 := singleton (i := 535) (by rw [show 2*535 = 1070 by decide, phi1070]; decide +kernel)
theorem cell537 : Covered 537 538 := singleton (i := 537) (by rw [show 2*537 = 1074 by decide, phi1074]; decide +kernel)
theorem cell538 : Covered 538 539 := singleton (i := 538) (by rw [show 2*538 = 1076 by decide, phi1076]; decide +kernel)
end GoldbachEnergy
