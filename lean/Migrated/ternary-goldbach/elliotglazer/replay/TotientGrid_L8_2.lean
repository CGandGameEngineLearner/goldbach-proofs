import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_8
import TotientGrid_L4_7
import TotientGrid_L4_8
import TotientGrid_L5_6
import TotientGrid_L6_4
import TotientGrid_L7_2
import TotientGrid_L7_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell96 : Covered 96 97 := singleton (i := 96) (by rw [show 2*96 = 192 by decide, phi192]; decide +kernel)
theorem grid100x104 : Covered 100 104 := pair grid100x102 grid102x104
theorem grid107x109 : Covered 107 109 := pair cell107 cell108
theorem grid111x113 : Covered 111 113 := pair cell111 cell112
theorem grid113x118 : Covered 113 118 := pair grid113x115 grid115x118
theorem grid120x122 : Covered 120 122 := pair cell120 cell121
theorem grid124x127 : Covered 124 127 := pair cell124 grid125x127
theorem phi256 : Nat.totient 256 = 128 := step (p := 2) (m := 128) (by decide +kernel) (by decide) phi128 (by decide +kernel)
end GoldbachEnergy
