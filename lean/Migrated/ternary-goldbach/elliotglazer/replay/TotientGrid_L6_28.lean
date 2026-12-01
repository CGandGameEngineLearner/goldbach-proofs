import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_44
import TotientGrid_L4_44
import TotientGrid_L4_45
import TotientGrid_L5_17
import TotientGrid_L5_35
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1224 : Nat.totient 1224 = 384 := step (p := 2) (m := 612) (by decide +kernel) (by decide) phi612 (by decide +kernel)
theorem grid614x616 : Covered 614 616 := pair cell614 cell615
theorem phi1232 : Nat.totient 1232 = 480 := step (p := 2) (m := 616) (by decide +kernel) (by decide) phi616 (by decide +kernel)
theorem grid617x619 : Covered 617 619 := pair cell617 cell618
theorem cell620 : Covered 620 621 := singleton (i := 620) (by rw [show 2*620 = 1240 by decide, phi1240]; decide +kernel)
theorem cell621 : Covered 621 622 := singleton (i := 621) (by rw [show 2*621 = 1242 by decide, phi1242]; decide +kernel)
theorem cell625 : Covered 625 626 := singleton (i := 625) (by rw [show 2*625 = 1250 by decide, phi1250]; decide +kernel)
theorem grid626x628 : Covered 626 628 := pair cell626 cell627
end GoldbachEnergy
