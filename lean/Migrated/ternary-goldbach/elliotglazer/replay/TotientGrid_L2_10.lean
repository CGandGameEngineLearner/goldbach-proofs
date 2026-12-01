import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_5
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi382 : Nat.totient 382 = 190 := step (p := 2) (m := 191) (by decide +kernel) (by decide) phi191 (by decide +kernel)
theorem phi386 : Nat.totient 386 = 192 := step (p := 2) (m := 193) (by decide +kernel) (by decide) phi193 (by decide +kernel)
theorem phi394 : Nat.totient 394 = 196 := step (p := 2) (m := 197) (by decide +kernel) (by decide) phi197 (by decide +kernel)
theorem phi398 : Nat.totient 398 = 198 := step (p := 2) (m := 199) (by decide +kernel) (by decide) phi199 (by decide +kernel)
theorem phi201 : Nat.totient 201 = 132 := step (p := 3) (m := 67) (by decide +kernel) (by decide) phi67 (by decide +kernel)
theorem phi203 : Nat.totient 203 = 168 := step (p := 7) (m := 29) (by decide +kernel) (by decide) phi29 (by decide +kernel)
theorem phi205 : Nat.totient 205 = 160 := step (p := 5) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi209 : Nat.totient 209 = 180 := step (p := 11) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
end GoldbachEnergy
