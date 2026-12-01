import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_15
import TotientGrid_L3_29
import TotientGrid_L3_30
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi808 : Nat.totient 808 = 400 := step (p := 2) (m := 404) (by decide +kernel) (by decide) phi404 (by decide +kernel)
theorem phi812 : Nat.totient 812 = 336 := step (p := 2) (m := 406) (by decide +kernel) (by decide) phi406 (by decide +kernel)
theorem cell407 : Covered 407 408 := singleton (i := 407) (by rw [show 2*407 = 814 by decide, phi814]; decide +kernel)
theorem phi820 : Nat.totient 820 = 320 := step (p := 2) (m := 410) (by decide +kernel) (by decide) phi410 (by decide +kernel)
theorem cell411 : Covered 411 412 := singleton (i := 411) (by rw [show 2*411 = 822 by decide, phi822]; decide +kernel)
theorem phi824 : Nat.totient 824 = 408 := step (p := 2) (m := 412) (by decide +kernel) (by decide) phi412 (by decide +kernel)
theorem cell413 : Covered 413 414 := singleton (i := 413) (by rw [show 2*413 = 826 by decide, phi826]; decide +kernel)
theorem cell415 : Covered 415 416 := singleton (i := 415) (by rw [show 2*415 = 830 by decide, phi830]; decide +kernel)
end GoldbachEnergy
