import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi167 : Nat.totient 167 = 166 := step (p := 167) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi173 : Nat.totient 173 = 172 := step (p := 173) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi179 : Nat.totient 179 = 178 := step (p := 179) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi181 : Nat.totient 181 = 180 := step (p := 181) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi191 : Nat.totient 191 = 190 := step (p := 191) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi193 : Nat.totient 193 = 192 := step (p := 193) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi197 : Nat.totient 197 = 196 := step (p := 197) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi199 : Nat.totient 199 = 198 := step (p := 199) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
