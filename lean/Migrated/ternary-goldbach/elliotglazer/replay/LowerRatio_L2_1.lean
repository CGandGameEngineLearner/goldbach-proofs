import Budget
import LowerRatio_L0_0
import LowerRatio_L1_0
import LowerRatio_L1_1
import LowerRatio_L1_2
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem phi527 : Nat.totient 527 = 480 := step (p := 17) (m := 31) (by decide +kernel) (by decide) phi31 (by decide +kernel)
theorem phi703 : Nat.totient 703 = 648 := step (p := 19) (m := 37) (by decide +kernel) (by decide) phi37 (by decide +kernel)
theorem phi1055 : Nat.totient 1055 = 840 := step (p := 5) (m := 211) (by decide +kernel) (by decide) phi211 (by decide +kernel)
theorem c2111 : Covered 2111 2112 := one (i := 2111) (by rw [phi2111]; decide)
theorem phi33 : Nat.totient 33 = 20 := step (p := 3) (m := 11) (by decide +kernel) (by decide) phi11 (by decide +kernel)
theorem c2113 : Covered 2113 2114 := one (i := 2113) (by rw [phi2113]; decide)
theorem phi1057 : Nat.totient 1057 = 900 := step (p := 7) (m := 151) (by decide +kernel) (by decide) phi151 (by decide +kernel)
theorem phi235 : Nat.totient 235 = 184 := step (p := 5) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
end LowerDenominators

end GoldbachEnergy