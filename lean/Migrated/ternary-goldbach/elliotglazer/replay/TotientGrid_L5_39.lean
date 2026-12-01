import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_24
import TotientGrid_L4_48
import TotientGrid_L4_49
import TotientGrid_L4_50
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1352 : Nat.totient 1352 = 624 := step (p := 2) (m := 676) (by decide +kernel) (by decide) phi676 (by decide +kernel)
theorem cell678 : Covered 678 679 := singleton (i := 678) (by rw [show 2*678 = 1356 by decide, phi1356]; decide +kernel)
theorem cell682 : Covered 682 683 := singleton (i := 682) (by rw [show 2*682 = 1364 by decide, phi1364]; decide +kernel)
theorem phi1372 : Nat.totient 1372 = 588 := step (p := 2) (m := 686) (by decide +kernel) (by decide) phi686 (by decide +kernel)
theorem phi1380 : Nat.totient 1380 = 352 := step (p := 2) (m := 690) (by decide +kernel) (by decide) phi690 (by decide +kernel)
theorem cell692 : Covered 692 693 := singleton (i := 692) (by rw [show 2*692 = 1384 by decide, phi1384]; decide +kernel)
theorem phi1386 : Nat.totient 1386 = 360 := step (p := 2) (m := 693) (by decide +kernel) (by decide) phi693 (by decide +kernel)
theorem grid698x700 : Covered 698 700 := pair cell698 cell699
end GoldbachEnergy
