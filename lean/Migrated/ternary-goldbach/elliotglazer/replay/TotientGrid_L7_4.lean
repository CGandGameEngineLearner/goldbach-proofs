import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_10
import TotientGrid_L3_11
import TotientGrid_L4_9
import TotientGrid_L6_2
import TotientGrid_L6_5
import TotientGrid_L6_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid131x133 : Covered 131 133 := pair cell131 cell132
theorem grid134x136 : Covered 134 136 := pair cell134 cell135
theorem grid136x138 : Covered 136 138 := pair cell136 cell137
theorem grid139x141 : Covered 139 141 := pair cell139 cell140
theorem phi288 : Nat.totient 288 = 96 := step (p := 2) (m := 144) (by decide +kernel) (by decide) phi144 (by decide +kernel)
theorem grid146x150 : Covered 146 150 := pair grid146x148 grid148x150
theorem grid150x152 : Covered 150 152 := pair cell150 cell151
theorem grid152x155 : Covered 152 155 := pair cell152 grid153x155
end GoldbachEnergy
