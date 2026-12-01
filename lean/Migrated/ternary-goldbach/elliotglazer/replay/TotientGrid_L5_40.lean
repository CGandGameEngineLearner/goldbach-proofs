import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_25
import TotientGrid_L4_50
import TotientGrid_L4_51
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell705 : Covered 705 706 := singleton (i := 705) (by rw [show 2*705 = 1410 by decide, phi1410]; decide +kernel)
theorem phi1416 : Nat.totient 1416 = 464 := step (p := 2) (m := 708) (by decide +kernel) (by decide) phi708 (by decide +kernel)
theorem cell710 : Covered 710 711 := singleton (i := 710) (by rw [show 2*710 = 1420 by decide, phi1420]; decide +kernel)
theorem cell711 : Covered 711 712 := singleton (i := 711) (by rw [show 2*711 = 1422 by decide, phi1422]; decide +kernel)
theorem phi1424 : Nat.totient 1424 = 704 := step (p := 2) (m := 712) (by decide +kernel) (by decide) phi712 (by decide +kernel)
theorem phi1428 : Nat.totient 1428 = 384 := step (p := 2) (m := 714) (by decide +kernel) (by decide) phi714 (by decide +kernel)
theorem cell715 : Covered 715 716 := singleton (i := 715) (by rw [show 2*715 = 1430 by decide, phi1430]; decide +kernel)
theorem cell716 : Covered 716 717 := singleton (i := 716) (by rw [show 2*716 = 1432 by decide, phi1432]; decide +kernel)
end GoldbachEnergy
