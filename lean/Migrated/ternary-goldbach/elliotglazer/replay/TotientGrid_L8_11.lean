import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_32
import TotientGrid_L3_33
import TotientGrid_L4_32
import TotientGrid_L5_26
import TotientGrid_L7_14
import TotientGrid_L7_15
import TotientGrid_L7_7
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi864 : Nat.totient 864 = 288 := step (p := 2) (m := 432) (by decide +kernel) (by decide) phi432 (by decide +kernel)
theorem grid439x441 : Covered 439 441 := pair cell439 cell440
theorem grid443x446 : Covered 443 446 := pair cell443 grid444x446
theorem phi896 : Nat.totient 896 = 384 := step (p := 2) (m := 448) (by decide +kernel) (by decide) phi448 (by decide +kernel)
theorem grid450x452 : Covered 450 452 := pair cell450 cell451
theorem grid455x457 : Covered 455 457 := pair cell455 cell456
theorem grid461x464 : Covered 461 464 := pair cell461 grid462x464
theorem grid464x466 : Covered 464 466 := pair cell464 cell465
end GoldbachEnergy
