import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_2
import LowerRatio_L1_6
import LowerRatio_L1_7
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi77 : Nat.totient 77 = 60 := step (p := 7) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem phi2157 : Nat.totient 2157 = 1436 := step (p := 3) (m := 719) (by decide +kernel) (by decide) phi719 (by decide +kernel)
theorem phi1079 : Nat.totient 1079 = 984 := step (p := 13) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
theorem phi2159 : Nat.totient 2159 = 2016 := step (p := 17) (m := 127) (by decide +kernel) (by decide) phi127 (by decide +kernel)
theorem phi15 : Nat.totient 15 = 8 := step (p := 3) (m := 5) (by decide +kernel) (by decide) phi5 (by decide +kernel)
theorem c2161 : Covered 2161 2162 := one (i := 2161) (by rw [phi2161]; decide)
theorem phi1081 : Nat.totient 1081 = 1012 := step (p := 23) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi721 : Nat.totient 721 = 612 := step (p := 7) (m := 103) (by decide +kernel) (by decide) phi103 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy