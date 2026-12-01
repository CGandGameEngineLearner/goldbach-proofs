import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_14
import TotientGrid_L4_14
import TotientGrid_L4_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid193x195 : Covered 193 195 := pair cell193 cell194
theorem cell195 : Covered 195 196 := singleton (i := 195) (by rw [show 2*195 = 390 by decide, phi390]; decide +kernel)
theorem phi392 : Nat.totient 392 = 168 := step (p := 2) (m := 196) (by decide +kernel) (by decide) phi196 (by decide +kernel)
theorem phi396 : Nat.totient 396 = 120 := step (p := 2) (m := 198) (by decide +kernel) (by decide) phi198 (by decide +kernel)
theorem grid202x204 : Covered 202 204 := pair cell202 cell203
theorem phi408 : Nat.totient 408 = 128 := step (p := 2) (m := 204) (by decide +kernel) (by decide) phi204 (by decide +kernel)
theorem cell207 : Covered 207 208 := singleton (i := 207) (by rw [show 2*207 = 414 by decide, phi414]; decide +kernel)
theorem phi420 : Nat.totient 420 = 96 := step (p := 2) (m := 210) (by decide +kernel) (by decide) phi210 (by decide +kernel)
end GoldbachEnergy
