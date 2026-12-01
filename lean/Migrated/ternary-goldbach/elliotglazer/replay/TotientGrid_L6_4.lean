import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_8
import TotientGrid_L5_2
import TotientGrid_L5_3
import TotientGrid_L5_5
import TotientGrid_L5_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid98x100 : Covered 98 100 := pair cell98 cell99
theorem cell100 : Covered 100 101 := singleton (i := 100) (by rw [show 2*100 = 200 by decide, phi200]; decide +kernel)
theorem grid102x104 : Covered 102 104 := pair cell102 cell103
theorem cell104 : Covered 104 105 := singleton (i := 104) (by rw [show 2*104 = 208 by decide, phi208]; decide +kernel)
theorem phi216 : Nat.totient 216 = 72 := step (p := 2) (m := 108) (by decide +kernel) (by decide) phi108 (by decide +kernel)
theorem grid109x111 : Covered 109 111 := pair cell109 cell110
theorem phi224 : Nat.totient 224 = 96 := step (p := 2) (m := 112) (by decide +kernel) (by decide) phi112 (by decide +kernel)
theorem grid113x115 : Covered 113 115 := pair cell113 cell114
end GoldbachEnergy
