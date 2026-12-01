import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L6_2
import TotientGrid_L6_3
import TotientGrid_L7_0
import TotientGrid_L7_3
import TotientGrid_L8_1
import TotientGrid_L9_0
import TotientGrid_L9_1
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid1x19 : Covered 1 19 := pair grid1x10 grid10x19
theorem grid28x37 : Covered 28 37 := pair grid28x32 grid32x37
theorem grid46x55 : Covered 46 55 := pair grid46x50 grid50x55
theorem grid64x68 : Covered 64 68 := pair grid64x66 grid66x68
theorem grid68x73 : Covered 68 73 := pair grid68x70 grid70x73
theorem grid77x82 : Covered 77 82 := pair grid77x79 grid79x82
theorem grid82x91 : Covered 82 91 := pair grid82x86 grid86x91
theorem grid95x100 : Covered 95 100 := pair grid95x97 grid97x100
end GoldbachEnergy
