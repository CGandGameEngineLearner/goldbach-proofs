import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_14
import TotientGrid_L1_3
import TotientGrid_L1_4
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi623 : Nat.totient 623 = 528 := step (p := 7) (m := 89) (by decide +kernel) (by decide) phi89 (by decide +kernel)
theorem phi629 : Nat.totient 629 = 576 := step (p := 17) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi1262 : Nat.totient 1262 = 630 := step (p := 2) (m := 631) (by decide +kernel) (by decide) phi631 (by decide +kernel)
theorem phi633 : Nat.totient 633 = 420 := step (p := 3) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem phi635 : Nat.totient 635 = 504 := step (p := 5) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem phi1282 : Nat.totient 1282 = 640 := step (p := 2) (m := 641) (by decide +kernel) (by decide) phi641 (by decide +kernel)
theorem phi1286 : Nat.totient 1286 = 642 := step (p := 2) (m := 643) (by decide +kernel) (by decide) phi643 (by decide +kernel)
theorem phi1294 : Nat.totient 1294 = 646 := step (p := 2) (m := 647) (by decide +kernel) (by decide) phi647 (by decide +kernel)
end GoldbachEnergy
