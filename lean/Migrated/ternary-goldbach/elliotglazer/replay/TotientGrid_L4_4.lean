import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_2
import TotientGrid_L3_4
import TotientGrid_L3_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell57 : Covered 57 58 := singleton (i := 57) (by rw [show 2*57 = 114 by decide, phi114]; decide +kernel)
theorem cell58 : Covered 58 59 := singleton (i := 58) (by rw [show 2*58 = 116 by decide, phi116]; decide +kernel)
theorem cell62 : Covered 62 63 := singleton (i := 62) (by rw [show 2*62 = 124 by decide, phi124]; decide +kernel)
theorem phi126 : Nat.totient 126 = 36 := step (p := 2) (m := 63) (by decide +kernel) (by decide) phi63 (by decide +kernel)
theorem cell65 : Covered 65 66 := singleton (i := 65) (by rw [show 2*65 = 130 by decide, phi130]; decide +kernel)
theorem phi132 : Nat.totient 132 = 40 := step (p := 2) (m := 66) (by decide +kernel) (by decide) phi66 (by decide +kernel)
theorem phi136 : Nat.totient 136 = 64 := step (p := 2) (m := 68) (by decide +kernel) (by decide) phi68 (by decide +kernel)
theorem cell69 : Covered 69 70 := singleton (i := 69) (by rw [show 2*69 = 138 by decide, phi138]; decide +kernel)
end GoldbachEnergy
