module
public import LadderCheck
public import Pilot4096_L0_11
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1408 : Covers 99999858355823706117 99999860049736098817 := ranges rs1408 99999859949407567873 (prime_of_thm2B (R := 23841824519493) (k := 8074563) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1424 : Covers 99999856757668052997 99999858456152237057 := ranges rs1424 99999858355823706113 (prime_of_thm2B (R := 23841824139553) (k := 7694623) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1440 : Covers 99999855160141545477 99999856857996583937 := ranges rs1440 99999856757668052993 (prime_of_thm2B (R := 23841823758523) (k := 7313593) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1456 : Covers 99999853564628303877 99999855260470076417 := ranges rs1456 99999855160141545473 (prime_of_thm2B (R := 23841823377643) (k := 6932713) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1472 : Covers 99999851970834726917 99999853664956834817 := ranges rs1472 99999853564628303873 (prime_of_thm2B (R := 23841822997243) (k := 6552313) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1488 : Covers 99999850377712238597 99999852071163257857 := ranges rs1488 99999851970834726913 (prime_of_thm2B (R := 23841822617253) (k := 6172323) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1504 : Covers 99999848785009180677 99999850478040769537 := ranges rs1504 99999850377712238593 (prime_of_thm2B (R := 23841822237423) (k := 5792493) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1520 : Covers 99999847187734331397 99999848885337711617 := ranges rs1520 99999848785009180673 (prime_of_thm2B (R := 23841821857693) (k := 5412762) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
