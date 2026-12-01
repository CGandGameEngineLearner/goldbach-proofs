import Totient
import TotientGrid_L0_0
import TotientGrid_L1_1
import TotientGrid_L1_2
import TotientGrid_L1_3
import TotientGrid_L1_6
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem phi458 : Nat.totient 458 = 228 := step (p := 2) (m := 229) (by decide +kernel) (by decide) phi229 (by decide +kernel)
theorem phi466 : Nat.totient 466 = 232 := step (p := 2) (m := 233) (by decide +kernel) (by decide) phi233 (by decide +kernel)
theorem phi235 : Nat.totient 235 = 184 := step (p := 5) (m := 47) (by decide +kernel) (by decide) phi47 (by decide +kernel)
theorem phi237 : Nat.totient 237 = 156 := step (p := 3) (m := 79) (by decide +kernel) (by decide) phi79 (by decide +kernel)
theorem phi478 : Nat.totient 478 = 238 := step (p := 2) (m := 239) (by decide +kernel) (by decide) phi239 (by decide +kernel)
theorem phi482 : Nat.totient 482 = 240 := step (p := 2) (m := 241) (by decide +kernel) (by decide) phi241 (by decide +kernel)
theorem phi247 : Nat.totient 247 = 216 := step (p := 13) (m := 19) (by decide +kernel) (by decide) phi19 (by decide +kernel)
theorem phi249 : Nat.totient 249 = 164 := step (p := 3) (m := 83) (by decide +kernel) (by decide) phi83 (by decide +kernel)
end GoldbachEnergy
