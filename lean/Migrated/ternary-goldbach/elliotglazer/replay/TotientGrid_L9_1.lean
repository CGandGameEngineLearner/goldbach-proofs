import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_6
import TotientGrid_L4_4
import TotientGrid_L4_6
import TotientGrid_L4_7
import TotientGrid_L5_3
import TotientGrid_L5_4
import TotientGrid_L5_6
import TotientGrid_L6_4
import TotientGrid_L8_1
import TotientGrid_L8_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid64x66 : Covered 64 66 := pair cell64 cell65
theorem grid70x73 : Covered 70 73 := pair cell70 grid71x73
theorem grid79x82 : Covered 79 82 := pair cell79 grid80x82
theorem grid86x91 : Covered 86 91 := pair grid86x88 grid88x91
theorem grid95x97 : Covered 95 97 := pair cell95 cell96
theorem grid106x109 : Covered 106 109 := pair cell106 grid107x109
theorem grid109x113 : Covered 109 113 := pair grid109x111 grid111x113
theorem grid118x122 : Covered 118 122 := pair grid118x120 grid120x122
end GoldbachEnergy
