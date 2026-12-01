import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_35
import TotientGrid_L3_36
import TotientGrid_L4_38
import TotientGrid_L5_30
import TotientGrid_L7_16
import TotientGrid_L7_17
import TotientGrid_L7_18
import TotientGrid_L8_12
import TotientGrid_L8_13
import TotientGrid_L8_14
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell480 : Covered 480 481 := singleton (i := 480) (by rw [show 2*480 = 960 by decide, phi960]; decide +kernel)
theorem grid486x488 : Covered 486 488 := pair cell486 cell487
theorem grid495x500 : Covered 495 500 := pair grid495x497 grid497x500
theorem grid503x505 : Covered 503 505 := pair cell503 cell504
theorem grid519x523 : Covered 519 523 := pair grid519x521 grid521x523
theorem grid528x530 : Covered 528 530 := pair cell528 cell529
theorem grid532x537 : Covered 532 537 := pair grid532x534 grid534x537
theorem grid539x541 : Covered 539 541 := pair cell539 cell540
end GoldbachEnergy
