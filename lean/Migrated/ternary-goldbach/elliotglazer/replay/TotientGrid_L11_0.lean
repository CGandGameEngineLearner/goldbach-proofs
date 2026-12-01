import Totient
import TotientGrid_L0_0
import TotientGrid_L10_0
import TotientGrid_L10_1
import TotientGrid_L1_0
import TotientGrid_L6_5
import TotientGrid_L7_2
import TotientGrid_L8_2
import TotientGrid_L9_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid19x37 : Covered 19 37 := pair grid19x28 grid28x37
theorem grid37x55 : Covered 37 55 := pair grid37x46 grid46x55
theorem grid64x73 : Covered 64 73 := pair grid64x68 grid68x73
theorem grid73x82 : Covered 73 82 := pair grid73x77 grid77x82
theorem grid91x100 : Covered 91 100 := pair grid91x95 grid95x100
theorem grid100x109 : Covered 100 109 := pair grid100x104 grid104x109
theorem grid109x127 : Covered 109 127 := pair grid109x118 grid118x127
theorem grid127x131 : Covered 127 131 := pair grid127x129 grid129x131
end GoldbachEnergy
