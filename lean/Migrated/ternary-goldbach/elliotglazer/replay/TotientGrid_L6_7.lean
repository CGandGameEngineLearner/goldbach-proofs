import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_13
import TotientGrid_L4_13
import TotientGrid_L5_10
import TotientGrid_L5_4
import TotientGrid_L5_5
import TotientGrid_L5_9
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi336 : Nat.totient 336 = 96 := step (p := 2) (m := 168) (by decide +kernel) (by decide) phi168 (by decide +kernel)
theorem grid171x173 : Covered 171 173 := pair cell171 cell172
theorem grid173x175 : Covered 173 175 := pair cell173 cell174
theorem phi352 : Nat.totient 352 = 160 := step (p := 2) (m := 176) (by decide +kernel) (by decide) phi176 (by decide +kernel)
theorem phi360 : Nat.totient 360 = 96 := step (p := 2) (m := 180) (by decide +kernel) (by decide) phi180 (by decide +kernel)
theorem grid182x184 : Covered 182 184 := pair cell182 cell183
theorem cell184 : Covered 184 185 := singleton (i := 184) (by rw [show 2*184 = 368 by decide, phi368]; decide +kernel)
theorem grid186x188 : Covered 186 188 := pair cell186 cell187
end GoldbachEnergy
