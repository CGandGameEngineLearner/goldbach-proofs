import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_24
import TotientGrid_L3_25
import TotientGrid_L4_24
import TotientGrid_L5_19
import TotientGrid_L6_14
import TotientGrid_L6_15
import TotientGrid_L6_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid330x332 : Covered 330 332 := pair cell330 cell331
theorem phi672 : Nat.totient 672 = 192 := step (p := 2) (m := 336) (by decide +kernel) (by decide) phi336 (by decide +kernel)
theorem grid339x341 : Covered 339 341 := pair cell339 cell340
theorem grid341x343 : Covered 341 343 := pair cell341 cell342
theorem grid344x346 : Covered 344 346 := pair cell344 cell345
theorem grid348x350 : Covered 348 350 := pair cell348 cell349
theorem grid350x352 : Covered 350 352 := pair cell350 cell351
theorem phi704 : Nat.totient 704 = 320 := step (p := 2) (m := 352) (by decide +kernel) (by decide) phi352 (by decide +kernel)
end GoldbachEnergy
