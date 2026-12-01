import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_3
import TotientGrid_L4_0
import TotientGrid_L4_1
import TotientGrid_L4_2
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell20 : Covered 20 21 := singleton (i := 20) (by rw [show 2*20 = 40 by decide, phi40]; decide +kernel)
theorem grid21x23 : Covered 21 23 := pair cell21 cell22
theorem phi48 : Nat.totient 48 = 16 := step (p := 2) (m := 24) (by decide +kernel) (by decide) phi24 (by decide +kernel)
theorem cell27 : Covered 27 28 := singleton (i := 27) (by rw [show 2*27 = 54 by decide, phi54]; decide +kernel)
theorem cell28 : Covered 28 29 := singleton (i := 28) (by rw [show 2*28 = 56 by decide, phi56]; decide +kernel)
theorem cell30 : Covered 30 31 := singleton (i := 30) (by rw [show 2*30 = 60 by decide, phi60]; decide +kernel)
theorem phi72 : Nat.totient 72 = 24 := step (p := 2) (m := 36) (by decide +kernel) (by decide) phi36 (by decide +kernel)
theorem grid37x39 : Covered 37 39 := pair cell37 cell38
end GoldbachEnergy
