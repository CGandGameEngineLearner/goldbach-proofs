import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L2_1
import LowerRatio_L2_2
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi1054 : Nat.totient 1054 = 480 := step (p := 2) (m := 527) (by decide +kernel) (by decide) phi527 (by decide +kernel)
theorem phi2109 : Nat.totient 2109 = 1296 := step (p := 3) (m := 703) (by decide +kernel) (by decide) phi703 (by decide +kernel)
theorem phi2110 : Nat.totient 2110 = 840 := step (p := 2) (m := 1055) (by decide +kernel) (by decide) phi1055 (by decide +kernel)
theorem phi66 : Nat.totient 66 = 20 := step (p := 2) (m := 33) (by decide +kernel) (by decide) phi33 (by decide +kernel)
theorem phi2114 : Nat.totient 2114 = 900 := step (p := 2) (m := 1057) (by decide +kernel) (by decide) phi1057 (by decide +kernel)
theorem phi705 : Nat.totient 705 = 368 := step (p := 3) (m := 235) (by decide +kernel) (by decide) phi235 (by decide +kernel)
theorem phi1058 : Nat.totient 1058 = 506 := step (p := 2) (m := 529) (by decide +kernel) (by decide) phi529 (by decide +kernel)
theorem c2117 : Covered 2117 2118 := one (i := 2117) (by rw [phi2117]; decide)
end LowerDenominators

end GoldbachEnergy