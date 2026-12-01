import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_7
import TotientGrid_L4_6
import TotientGrid_L5_3
import TotientGrid_L5_5
import TotientGrid_L6_1
import TotientGrid_L6_2
import TotientGrid_L6_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi128 : Nat.totient 128 = 64 := step (p := 2) (m := 64) (by decide +kernel) (by decide) phi64 (by decide +kernel)
theorem cell72 : Covered 72 73 := singleton (i := 72) (by rw [show 2*72 = 144 by decide, phi144]; decide +kernel)
theorem grid73x77 : Covered 73 77 := pair grid73x75 grid75x77
theorem cell80 : Covered 80 81 := singleton (i := 80) (by rw [show 2*80 = 160 by decide, phi160]; decide +kernel)
theorem grid84x86 : Covered 84 86 := pair cell84 cell85
theorem grid89x91 : Covered 89 91 := pair cell89 cell90
theorem grid91x95 : Covered 91 95 := pair grid91x93 grid93x95
theorem phi192 : Nat.totient 192 = 64 := step (p := 2) (m := 96) (by decide +kernel) (by decide) phi96 (by decide +kernel)
end GoldbachEnergy
