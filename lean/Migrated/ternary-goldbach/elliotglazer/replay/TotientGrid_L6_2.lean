import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_5
import TotientGrid_L4_3
import TotientGrid_L4_4
import TotientGrid_L5_1
import TotientGrid_L5_2
import TotientGrid_L5_3
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem grid50x52 : Covered 50 52 := pair cell50 cell51
theorem cell54 : Covered 54 55 := singleton (i := 54) (by rw [show 2*54 = 108 by decide, phi108]; decide +kernel)
theorem cell56 : Covered 56 57 := singleton (i := 56) (by rw [show 2*56 = 112 by decide, phi112]; decide +kernel)
theorem cell60 : Covered 60 61 := singleton (i := 60) (by rw [show 2*60 = 120 by decide, phi120]; decide +kernel)
theorem grid62x64 : Covered 62 64 := pair cell62 cell63
theorem grid66x68 : Covered 66 68 := pair cell66 cell67
theorem grid68x70 : Covered 68 70 := pair cell68 cell69
theorem phi144 : Nat.totient 144 = 48 := step (p := 2) (m := 72) (by decide +kernel) (by decide) phi72 (by decide +kernel)
end GoldbachEnergy
