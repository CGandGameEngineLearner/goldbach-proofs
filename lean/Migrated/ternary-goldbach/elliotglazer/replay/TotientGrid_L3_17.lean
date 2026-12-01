import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_11
import TotientGrid_L2_12
import TotientGrid_L2_4
import TotientGrid_L2_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi442 : Nat.totient 442 = 192 := step (p := 2) (m := 221) (by decide +kernel) (by decide) phi221 (by decide +kernel)
theorem cell223 : Covered 223 224 := singleton (i := 223) (by rw [show 2*223 = 446 by decide, phi446]; decide +kernel)
theorem phi452 : Nat.totient 452 = 224 := step (p := 2) (m := 226) (by decide +kernel) (by decide) phi226 (by decide +kernel)
theorem cell227 : Covered 227 228 := singleton (i := 227) (by rw [show 2*227 = 454 by decide, phi454]; decide +kernel)
theorem cell229 : Covered 229 230 := singleton (i := 229) (by rw [show 2*229 = 458 by decide, phi458]; decide +kernel)
theorem phi231 : Nat.totient 231 = 120 := step (p := 3) (m := 77) (by decide +kernel) (by decide) phi77 (by decide +kernel)
theorem cell233 : Covered 233 234 := singleton (i := 233) (by rw [show 2*233 = 466 by decide, phi466]; decide +kernel)
theorem phi470 : Nat.totient 470 = 184 := step (p := 2) (m := 235) (by decide +kernel) (by decide) phi235 (by decide +kernel)
end GoldbachEnergy
