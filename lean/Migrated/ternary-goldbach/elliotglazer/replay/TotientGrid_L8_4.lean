import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_14
import TotientGrid_L3_15
import TotientGrid_L4_14
import TotientGrid_L5_10
import TotientGrid_L5_11
import TotientGrid_L6_7
import TotientGrid_L7_2
import TotientGrid_L7_5
import TotientGrid_L7_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid175x177 : Covered 175 177 := pair cell175 cell176
theorem grid180x182 : Covered 180 182 := pair cell180 cell181
theorem grid182x186 : Covered 182 186 := pair grid182x184 grid184x186
theorem grid188x191 : Covered 188 191 := pair cell188 grid189x191
theorem phi384 : Nat.totient 384 = 128 := step (p := 2) (m := 192) (by decide +kernel) (by decide) phi192 (by decide +kernel)
theorem grid197x200 : Covered 197 200 := pair cell197 grid198x200
theorem grid200x202 : Covered 200 202 := pair cell200 cell201
theorem grid207x209 : Covered 207 209 := pair cell207 cell208
end GoldbachEnergy
