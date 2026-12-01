import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_12
import TotientGrid_L2_17
import TotientGrid_L2_33
import TotientGrid_L2_34
import TotientGrid_L2_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1406 : Nat.totient 1406 = 648 := step (p := 2) (m := 703) (by decide +kernel) (by decide) phi703 (by decide +kernel)
theorem phi705 : Nat.totient 705 = 368 := step (p := 3) (m := 235) (by decide +kernel) (by decide) phi235 (by decide +kernel)
theorem phi1412 : Nat.totient 1412 = 704 := step (p := 2) (m := 706) (by decide +kernel) (by decide) phi706 (by decide +kernel)
theorem phi1414 : Nat.totient 1414 = 600 := step (p := 2) (m := 707) (by decide +kernel) (by decide) phi707 (by decide +kernel)
theorem cell709 : Covered 709 710 := singleton (i := 709) (by rw [show 2*709 = 1418 by decide, phi1418]; decide +kernel)
theorem phi711 : Nat.totient 711 = 468 := step (p := 3) (m := 237) (by decide +kernel) (by decide) phi237 (by decide +kernel)
theorem phi1426 : Nat.totient 1426 = 660 := step (p := 2) (m := 713) (by decide +kernel) (by decide) phi713 (by decide +kernel)
theorem phi715 : Nat.totient 715 = 480 := step (p := 5) (m := 143) (by decide +kernel) (by decide) phi143 (by decide +kernel)
end GoldbachEnergy
