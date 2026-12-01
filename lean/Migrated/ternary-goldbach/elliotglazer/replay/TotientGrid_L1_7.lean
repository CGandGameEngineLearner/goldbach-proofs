import Totient
import TotientGrid_L0_0
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi257 : Nat.totient 257 = 256 := step (p := 257) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi263 : Nat.totient 263 = 262 := step (p := 263) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi269 : Nat.totient 269 = 268 := step (p := 269) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi271 : Nat.totient 271 = 270 := step (p := 271) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi277 : Nat.totient 277 = 276 := step (p := 277) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi281 : Nat.totient 281 = 280 := step (p := 281) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi283 : Nat.totient 283 = 282 := step (p := 283) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
theorem phi293 : Nat.totient 293 = 292 := step (p := 293) (m := 1) (by decide +kernel) (by decide) phi1 (by decide +kernel)
end GoldbachEnergy
