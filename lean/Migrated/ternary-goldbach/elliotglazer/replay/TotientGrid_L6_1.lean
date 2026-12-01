import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_2
import TotientGrid_L3_3
import TotientGrid_L5_0
import TotientGrid_L5_1
import TotientGrid_L5_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid28x30 : Covered 28 30 := pair cell28 cell29
theorem grid30x32 : Covered 30 32 := pair cell30 cell31
theorem phi64 : Nat.totient 64 = 32 := step (p := 2) (m := 32) (by decide +kernel) (by decide) phi32 (by decide +kernel)
theorem cell36 : Covered 36 37 := singleton (i := 36) (by rw [show 2*36 = 72 by decide, phi72]; decide +kernel)
theorem cell40 : Covered 40 41 := singleton (i := 40) (by rw [show 2*40 = 80 by decide, phi80]; decide +kernel)
theorem grid41x43 : Covered 41 43 := pair cell41 cell42
theorem grid44x46 : Covered 44 46 := pair cell44 cell45
theorem phi96 : Nat.totient 96 = 32 := step (p := 2) (m := 48) (by decide +kernel) (by decide) phi48 (by decide +kernel)
end GoldbachEnergy
