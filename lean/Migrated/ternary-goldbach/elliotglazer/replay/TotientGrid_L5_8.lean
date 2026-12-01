import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L4_10
import TotientGrid_L4_11
import TotientGrid_L4_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid141x143 : Covered 141 143 := pair cell141 cell142
theorem cell147 : Covered 147 148 := singleton (i := 147) (by rw [show 2*147 = 294 by decide, phi294]; decide +kernel)
theorem cell148 : Covered 148 149 := singleton (i := 148) (by rw [show 2*148 = 296 by decide, phi296]; decide +kernel)
theorem phi300 : Nat.totient 300 = 80 := step (p := 2) (m := 150) (by decide +kernel) (by decide) phi150 (by decide +kernel)
theorem phi304 : Nat.totient 304 = 144 := step (p := 2) (m := 152) (by decide +kernel) (by decide) phi152 (by decide +kernel)
theorem cell153 : Covered 153 154 := singleton (i := 153) (by rw [show 2*153 = 306 by decide, phi306]; decide +kernel)
theorem cell154 : Covered 154 155 := singleton (i := 154) (by rw [show 2*154 = 308 by decide, phi308]; decide +kernel)
theorem phi312 : Nat.totient 312 = 96 := step (p := 2) (m := 156) (by decide +kernel) (by decide) phi156 (by decide +kernel)
end GoldbachEnergy
