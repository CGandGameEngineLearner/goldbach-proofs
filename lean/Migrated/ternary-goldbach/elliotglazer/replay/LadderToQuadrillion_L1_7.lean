module
public import LadderCheck
public import LadderToQuadrillion_L0_7
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c896 : Covers 908976027860997 910674092614657 := ranges rs896 910573764083713 (prime_of_thm2B (R := 217097703) (k := 7382502) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c912 : Covers 907378081923077 909076356391937 := ranges rs912 908976027860993 (prime_of_thm2B (R := 216716773) (k := 7001572) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c928 : Covers 905778709921797 907478410454017 := ranges rs928 907378081923073 (prime_of_thm2B (R := 216335793) (k := 6620592) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c944 : Covers 904178289344517 905879038452737 := ranges rs944 905778709921793 (prime_of_thm2B (R := 215954473) (k := 6239272) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c960 : Covers 902581853356037 904278617875457 := ranges rs960 904178289344513 (prime_of_thm2B (R := 215572903) (k := 5857702) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c976 : Covers 900986130399237 902682181886977 := ranges rs976 902581853356033 (prime_of_thm2B (R := 215192283) (k := 5477082) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c992 : Covers 899387974746117 901086458930177 := ranges rs992 900986130399233 (prime_of_thm2B (R := 214811833) (k := 5096632) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1008 : Covers 897790196580357 899488303277057 := ranges rs1008 899387974746113 (prime_of_thm2B (R := 214430803) (k := 4715602) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
