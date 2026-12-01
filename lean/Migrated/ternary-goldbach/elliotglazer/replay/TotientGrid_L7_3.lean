import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_7
import TotientGrid_L3_8
import TotientGrid_L4_8
import TotientGrid_L5_6
import TotientGrid_L5_7
import TotientGrid_L6_4
import TotientGrid_L6_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid97x100 : Covered 97 100 := pair cell97 grid98x100
theorem grid100x102 : Covered 100 102 := pair cell100 cell101
theorem grid104x106 : Covered 104 106 := pair cell104 cell105
theorem cell108 : Covered 108 109 := singleton (i := 108) (by rw [show 2*108 = 216 by decide, phi216]; decide +kernel)
theorem cell112 : Covered 112 113 := singleton (i := 112) (by rw [show 2*112 = 224 by decide, phi224]; decide +kernel)
theorem grid115x118 : Covered 115 118 := pair cell115 grid116x118
theorem cell120 : Covered 120 121 := singleton (i := 120) (by rw [show 2*120 = 240 by decide, phi240]; decide +kernel)
theorem grid125x127 : Covered 125 127 := pair cell125 cell126
end GoldbachEnergy
