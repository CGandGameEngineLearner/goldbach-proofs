import Totient
import TotientGrid_L0_0
import TotientGrid_L1_0
import TotientGrid_L3_13
import TotientGrid_L3_18
import TotientGrid_L3_19
import TotientGrid_L3_36
import TotientGrid_L3_37
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem cell502 : Covered 502 503 := singleton (i := 502) (by rw [show 2*502 = 1004 by decide, phi1004]; decide +kernel)
theorem cell505 : Covered 505 506 := singleton (i := 505) (by rw [show 2*505 = 1010 by decide, phi1010]; decide +kernel)
theorem phi1012 : Nat.totient 1012 = 440 := step (p := 2) (m := 506) (by decide +kernel) (by decide) phi506 (by decide +kernel)
theorem phi1014 : Nat.totient 1014 = 312 := step (p := 2) (m := 507) (by decide +kernel) (by decide) phi507 (by decide +kernel)
theorem phi1016 : Nat.totient 1016 = 504 := step (p := 2) (m := 508) (by decide +kernel) (by decide) phi508 (by decide +kernel)
theorem cell511 : Covered 511 512 := singleton (i := 511) (by rw [show 2*511 = 1022 by decide, phi1022]; decide +kernel)
theorem phi513 : Nat.totient 513 = 324 := step (p := 3) (m := 171) (by decide +kernel) (by decide) phi171 (by decide +kernel)
theorem cell514 : Covered 514 515 := singleton (i := 514) (by rw [show 2*514 = 1028 by decide, phi1028]; decide +kernel)
end GoldbachEnergy
