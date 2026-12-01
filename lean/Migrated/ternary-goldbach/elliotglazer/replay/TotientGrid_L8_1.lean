import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_5
import TotientGrid_L5_2
import TotientGrid_L5_3
import TotientGrid_L5_4
import TotientGrid_L6_3
import TotientGrid_L7_1
import TotientGrid_L7_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid52x55 : Covered 52 55 := pair cell52 grid53x55
theorem grid55x59 : Covered 55 59 := pair grid55x57 grid57x59
theorem grid59x64 : Covered 59 64 := pair grid59x61 grid61x64
theorem cell64 : Covered 64 65 := singleton (i := 64) (by rw [show 2*64 = 128 by decide, phi128]; decide +kernel)
theorem grid71x73 : Covered 71 73 := pair cell71 cell72
theorem grid80x82 : Covered 80 82 := pair cell80 cell81
theorem grid82x86 : Covered 82 86 := pair grid82x84 grid84x86
theorem grid88x91 : Covered 88 91 := pair cell88 grid89x91
end GoldbachEnergy
