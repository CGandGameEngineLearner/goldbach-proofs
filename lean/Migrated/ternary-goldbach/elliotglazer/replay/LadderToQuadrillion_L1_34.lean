module
public import LadderCheck
public import LadderToQuadrillion_L0_34
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c4352 : Covers 564007526203397 565705800672257 := ranges rs4352 565605472141313 (prime_of_thm2B (R := 134850853) (k := 633124) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4368 : Covers 562416668639237 564107854734337 := ranges rs4368 564007526203393 (prime_of_thm2B (R := 134469873) (k := 252144) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4384 : Covers 560817003036677 562516997170177 := ranges rs4384 562416668639233 (prime_of_thm2B (R := 134090583) (k := 8261462) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4400 : Covers 559221993111557 560917331567617 := ranges rs4400 560817003036673 (prime_of_thm2B (R := 133709193) (k := 7880072) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4416 : Covers 557622327508997 559322321642497 := ranges rs4416 559221993111553 (prime_of_thm2B (R := 133328913) (k := 7499792) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4432 : Covers 556026352893957 557722656039937 := ranges rs4432 557622327508993 (prime_of_thm2B (R := 132947523) (k := 7118402) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4448 : Covers 554431468797957 556126681424897 := ranges rs4448 556026352893953 (prime_of_thm2B (R := 132567013) (k := 6737892) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4464 : Covers 552832516227077 554531797328897 := ranges rs4464 554431468797953 (prime_of_thm2B (R := 132186763) (k := 6357642) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
