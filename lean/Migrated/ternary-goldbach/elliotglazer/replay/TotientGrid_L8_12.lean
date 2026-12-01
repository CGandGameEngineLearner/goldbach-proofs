import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_33
import TotientGrid_L5_26
import TotientGrid_L6_21
import TotientGrid_L6_22
import TotientGrid_L7_15
import TotientGrid_L7_16
import TotientGrid_L7_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid468x470 : Covered 468 470 := pair cell468 cell469
theorem grid470x473 : Covered 470 473 := pair cell470 grid471x473
theorem grid473x477 : Covered 473 477 := pair grid473x475 grid475x477
theorem phi960 : Nat.totient 960 = 256 := step (p := 2) (m := 480) (by decide +kernel) (by decide) phi480 (by decide +kernel)
theorem grid482x486 : Covered 482 486 := pair grid482x484 grid484x486
theorem cell486 : Covered 486 487 := singleton (i := 486) (by rw [show 2*486 = 972 by decide, phi972]; decide +kernel)
theorem grid488x491 : Covered 488 491 := pair cell488 grid489x491
theorem grid491x495 : Covered 491 495 := pair grid491x493 grid493x495
end GoldbachEnergy
