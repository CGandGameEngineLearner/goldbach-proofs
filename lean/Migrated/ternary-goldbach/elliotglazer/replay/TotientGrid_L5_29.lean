import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_18
import TotientGrid_L4_36
import TotientGrid_L4_37
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1020 : Nat.totient 1020 = 256 := step (p := 2) (m := 510) (by decide +kernel) (by decide) phi510 (by decide +kernel)
theorem phi1026 : Nat.totient 1026 = 324 := step (p := 2) (m := 513) (by decide +kernel) (by decide) phi513 (by decide +kernel)
theorem grid514x516 : Covered 514 516 := pair cell514 cell515
theorem phi1032 : Nat.totient 1032 = 336 := step (p := 2) (m := 516) (by decide +kernel) (by decide) phi516 (by decide +kernel)
theorem cell518 : Covered 518 519 := singleton (i := 518) (by rw [show 2*518 = 1036 by decide, phi1036]; decide +kernel)
theorem phi1044 : Nat.totient 1044 = 336 := step (p := 2) (m := 522) (by decide +kernel) (by decide) phi522 (by decide +kernel)
theorem cell524 : Covered 524 525 := singleton (i := 524) (by rw [show 2*524 = 1048 by decide, phi1048]; decide +kernel)
theorem phi1050 : Nat.totient 1050 = 240 := step (p := 2) (m := 525) (by decide +kernel) (by decide) phi525 (by decide +kernel)
end GoldbachEnergy
