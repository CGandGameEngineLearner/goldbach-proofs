import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_33
import TotientGrid_L4_32
import TotientGrid_L5_25
import TotientGrid_L6_20
import TotientGrid_L6_21
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid441x443 : Covered 441 443 := pair cell441 cell442
theorem grid444x446 : Covered 444 446 := pair cell444 cell445
theorem cell450 : Covered 450 451 := singleton (i := 450) (by rw [show 2*450 = 900 by decide, phi900]; decide +kernel)
theorem cell456 : Covered 456 457 := singleton (i := 456) (by rw [show 2*456 = 912 by decide, phi912]; decide +kernel)
theorem grid459x461 : Covered 459 461 := pair cell459 cell460
theorem grid462x464 : Covered 462 464 := pair cell462 cell463
theorem cell464 : Covered 464 465 := singleton (i := 464) (by rw [show 2*464 = 928 by decide, phi928]; decide +kernel)
theorem cell468 : Covered 468 469 := singleton (i := 468) (by rw [show 2*468 = 936 by decide, phi936]; decide +kernel)
end GoldbachEnergy
