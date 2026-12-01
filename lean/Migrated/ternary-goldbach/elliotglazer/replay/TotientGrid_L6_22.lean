import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_36
import TotientGrid_L4_35
import TotientGrid_L5_14
import TotientGrid_L5_27
import TotientGrid_L5_28
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell488 : Covered 488 489 := singleton (i := 488) (by rw [show 2*488 = 976 by decide, phi976]; decide +kernel)
theorem cell490 : Covered 490 491 := singleton (i := 490) (by rw [show 2*490 = 980 by decide, phi980]; decide +kernel)
theorem cell492 : Covered 492 493 := singleton (i := 492) (by rw [show 2*492 = 984 by decide, phi984]; decide +kernel)
theorem grid493x495 : Covered 493 495 := pair cell493 cell494
theorem cell495 : Covered 495 496 := singleton (i := 495) (by rw [show 2*495 = 990 by decide, phi990]; decide +kernel)
theorem phi992 : Nat.totient 992 = 480 := step (p := 2) (m := 496) (by decide +kernel) (by decide) phi496 (by decide +kernel)
theorem grid498x500 : Covered 498 500 := pair cell498 cell499
theorem phi1000 : Nat.totient 1000 = 400 := step (p := 2) (m := 500) (by decide +kernel) (by decide) phi500 (by decide +kernel)
end GoldbachEnergy
