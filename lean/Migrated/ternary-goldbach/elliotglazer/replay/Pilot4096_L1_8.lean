module
public import LadderCheck
public import Pilot4096_L0_8
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1024 : Covers 99999896591644229637 99999898290463958017 := ranges rs1024 99999898190135427073 (prime_of_thm2B (R := 23841833636793) (k := 414621) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1040 : Covers 99999894998983114757 99999896691972760577 := ranges rs1040 99999896591644229633 (prime_of_thm2B (R := 23841833255683) (k := 33198) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1056 : Covers 99999893403092385797 99999895099311645697 := ranges rs1056 99999894998983114753 (prime_of_thm2B (R := 23841832875963) (k := 8042425) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1072 : Covers 99999891813996429317 99999893503420916737 := ranges rs1072 99999893403092385793 (prime_of_thm2B (R := 23841832495473) (k := 7661935) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1088 : Covers 99999890224271327237 99999891914324960257 := ranges rs1088 99999891813996429313 (prime_of_thm2B (R := 23841832116603) (k := 7283065) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1104 : Covers 99999888628045053957 99999890324599858177 := ranges rs1104 99999890224271327233 (prime_of_thm2B (R := 23841831737583) (k := 6904045) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1120 : Covers 99999887033915932677 99999888728373584897 := ranges rs1120 99999888628045053953 (prime_of_thm2B (R := 23841831357013) (k := 6523475) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1136 : Covers 99999885439535153157 99999887134244463617 := ranges rs1136 99999887033915932673 (prime_of_thm2B (R := 23841830976943) (k := 6143405) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
