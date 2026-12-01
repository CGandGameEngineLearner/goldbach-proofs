import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L2_1
import TotientGrid_L2_3
import TotientGrid_L2_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell61 : Covered 61 62 := singleton (i := 61) (by rw [show 2*61 = 122 by decide, phi122]; decide +kernel)
theorem phi124 : Nat.totient 124 = 60 := step (p := 2) (m := 62) (by decide +kernel) (by decide) phi62 (by decide +kernel)
theorem phi63 : Nat.totient 63 = 36 := step (p := 3) (m := 21) (by decide +kernel) (by decide) phi21 (by decide +kernel)
theorem phi130 : Nat.totient 130 = 48 := step (p := 2) (m := 65) (by decide +kernel) (by decide) phi65 (by decide +kernel)
theorem cell67 : Covered 67 68 := singleton (i := 67) (by rw [show 2*67 = 134 by decide, phi134]; decide +kernel)
theorem phi138 : Nat.totient 138 = 44 := step (p := 2) (m := 69) (by decide +kernel) (by decide) phi69 (by decide +kernel)
theorem cell71 : Covered 71 72 := singleton (i := 71) (by rw [show 2*71 = 142 by decide, phi142]; decide +kernel)
theorem cell73 : Covered 73 74 := singleton (i := 73) (by rw [show 2*73 = 146 by decide, phi146]; decide +kernel)
end GoldbachEnergy
