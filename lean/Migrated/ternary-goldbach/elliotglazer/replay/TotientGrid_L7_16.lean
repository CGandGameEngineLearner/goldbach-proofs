import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_35
import TotientGrid_L4_33
import TotientGrid_L4_35
import TotientGrid_L5_27
import TotientGrid_L6_10
import TotientGrid_L6_21
import TotientGrid_L6_22
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid471x473 : Covered 471 473 := pair cell471 cell472
theorem grid475x477 : Covered 475 477 := pair cell475 cell476
theorem grid484x486 : Covered 484 486 := pair cell484 cell485
theorem phi972 : Nat.totient 972 = 324 := step (p := 2) (m := 486) (by decide +kernel) (by decide) phi486 (by decide +kernel)
theorem grid489x491 : Covered 489 491 := pair cell489 cell490
theorem grid491x493 : Covered 491 493 := pair cell491 cell492
theorem cell496 : Covered 496 497 := singleton (i := 496) (by rw [show 2*496 = 992 by decide, phi992]; decide +kernel)
theorem grid497x500 : Covered 497 500 := pair cell497 grid498x500
end GoldbachEnergy
