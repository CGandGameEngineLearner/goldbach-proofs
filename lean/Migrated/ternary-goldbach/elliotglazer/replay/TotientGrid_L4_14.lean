import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_14
import TotientGrid_L3_15
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell194 : Covered 194 195 := singleton (i := 194) (by rw [show 2*194 = 388 by decide, phi388]; decide +kernel)
theorem phi390 : Nat.totient 390 = 96 := step (p := 2) (m := 195) (by decide +kernel) (by decide) phi195 (by decide +kernel)
theorem cell201 : Covered 201 202 := singleton (i := 201) (by rw [show 2*201 = 402 by decide, phi402]; decide +kernel)
theorem cell202 : Covered 202 203 := singleton (i := 202) (by rw [show 2*202 = 404 by decide, phi404]; decide +kernel)
theorem cell203 : Covered 203 204 := singleton (i := 203) (by rw [show 2*203 = 406 by decide, phi406]; decide +kernel)
theorem cell205 : Covered 205 206 := singleton (i := 205) (by rw [show 2*205 = 410 by decide, phi410]; decide +kernel)
theorem cell206 : Covered 206 207 := singleton (i := 206) (by rw [show 2*206 = 412 by decide, phi412]; decide +kernel)
theorem phi414 : Nat.totient 414 = 132 := step (p := 2) (m := 207) (by decide +kernel) (by decide) phi207 (by decide +kernel)
end GoldbachEnergy
