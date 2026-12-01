import Totient
import TotientGrid_L0_0
import TotientGrid_L3_22
import TotientGrid_L3_43
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi1196 : Nat.totient 1196 = 528 := step (p := 2) (m := 598) (by decide +kernel) (by decide) phi598 (by decide +kernel)
theorem phi1204 : Nat.totient 1204 = 504 := step (p := 2) (m := 602) (by decide +kernel) (by decide) phi602 (by decide +kernel)
theorem phi1206 : Nat.totient 1206 = 396 := step (p := 2) (m := 603) (by decide +kernel) (by decide) phi603 (by decide +kernel)
theorem phi1208 : Nat.totient 1208 = 600 := step (p := 2) (m := 604) (by decide +kernel) (by decide) phi604 (by decide +kernel)
theorem phi1210 : Nat.totient 1210 = 440 := step (p := 2) (m := 605) (by decide +kernel) (by decide) phi605 (by decide +kernel)
theorem phi1212 : Nat.totient 1212 = 400 := step (p := 2) (m := 606) (by decide +kernel) (by decide) phi606 (by decide +kernel)
theorem phi1218 : Nat.totient 1218 = 336 := step (p := 2) (m := 609) (by decide +kernel) (by decide) phi609 (by decide +kernel)
theorem phi1220 : Nat.totient 1220 = 480 := step (p := 2) (m := 610) (by decide +kernel) (by decide) phi610 (by decide +kernel)
end GoldbachEnergy
