import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_13
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1154 : Nat.totient 1154 = 576 := step (p := 2) (m := 577) (by decide +kernel) (by decide) phi577 (by decide +kernel)
theorem phi579 : Nat.totient 579 = 384 := step (p := 3) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
theorem phi581 : Nat.totient 581 = 492 := step (p := 7) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi583 : Nat.totient 583 = 520 := step (p := 11) (m := 53) (by decide +kernel) (by decide) phi53 (by decide +kernel)
theorem phi1174 : Nat.totient 1174 = 586 := step (p := 2) (m := 587) (by decide +kernel) (by decide) phi587 (by decide +kernel)
theorem phi589 : Nat.totient 589 = 540 := step (p := 19) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi591 : Nat.totient 591 = 392 := step (p := 3) (m := 197) (by decide +kernel) (by decide) phi197 (by decide +kernel)
theorem phi1186 : Nat.totient 1186 = 592 := step (p := 2) (m := 593) (by decide +kernel) (by decide) phi593 (by decide +kernel)
end GoldbachEnergy
