import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_11
import TotientGrid_L1_4
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi447 : Nat.totient 447 = 296 := step (p := 3) (m := 149) (by decide +kernel) (by decide) phi149 (by decide +kernel)
theorem phi898 : Nat.totient 898 = 448 := step (p := 2) (m := 449) (by decide +kernel) (by decide) phi449 (by decide +kernel)
theorem phi451 : Nat.totient 451 = 400 := step (p := 11) (m := 41) (by decide +kernel) (by decide) phi41 (by decide +kernel)
theorem phi453 : Nat.totient 453 = 300 := step (p := 3) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi914 : Nat.totient 914 = 456 := step (p := 2) (m := 457) (by decide +kernel) (by decide) phi457 (by decide +kernel)
theorem phi922 : Nat.totient 922 = 460 := step (p := 2) (m := 461) (by decide +kernel) (by decide) phi461 (by decide +kernel)
theorem phi926 : Nat.totient 926 = 462 := step (p := 2) (m := 463) (by decide +kernel) (by decide) phi463 (by decide +kernel)
theorem phi934 : Nat.totient 934 = 466 := step (p := 2) (m := 467) (by decide +kernel) (by decide) phi467 (by decide +kernel)
end GoldbachEnergy
