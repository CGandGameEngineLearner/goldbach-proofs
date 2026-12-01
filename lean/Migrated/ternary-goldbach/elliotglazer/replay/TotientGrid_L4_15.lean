import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_16
import TotientGrid_L3_8
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell209 : Covered 209 210 := singleton (i := 209) (by rw [show 2*209 = 418 by decide, phi418]; decide +kernel)
theorem phi424 : Nat.totient 424 = 208 := step (p := 2) (m := 212) (by decide +kernel) (by decide) phi212 (by decide +kernel)
theorem cell213 : Covered 213 214 := singleton (i := 213) (by rw [show 2*213 = 426 by decide, phi426]; decide +kernel)
theorem cell214 : Covered 214 215 := singleton (i := 214) (by rw [show 2*214 = 428 by decide, phi428]; decide +kernel)
theorem cell215 : Covered 215 216 := singleton (i := 215) (by rw [show 2*215 = 430 by decide, phi430]; decide +kernel)
theorem cell217 : Covered 217 218 := singleton (i := 217) (by rw [show 2*217 = 434 by decide, phi434]; decide +kernel)
theorem cell218 : Covered 218 219 := singleton (i := 218) (by rw [show 2*218 = 436 by decide, phi436]; decide +kernel)
theorem cell219 : Covered 219 220 := singleton (i := 219) (by rw [show 2*219 = 438 by decide, phi438]; decide +kernel)
end GoldbachEnergy
