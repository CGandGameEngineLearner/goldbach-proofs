module
public import LadderCheck
public import LadderToQuadrillion_L0_69
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c8832 : Covers 116782815772677 118480796640257 := ranges rs8832 118380468109313 (prime_of_thm2B (R := 28224103) (k := 3058278) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8848 : Covers 115184995663877 116883144303617 := ranges rs8848 116782815772673 (prime_of_thm2B (R := 27843193) (k := 2677368) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8864 : Covers 113587762757637 115285324194817 := ranges rs8864 115184995663873 (prime_of_thm2B (R := 27462243) (k := 2296418) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8880 : Covers 111987929382917 113688091288577 := ranges rs8880 113587762757633 (prime_of_thm2B (R := 27081433) (k := 1915608) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8896 : Covers 110389941501957 112088257913857 := ranges rs8896 111987929382913 (prime_of_thm2B (R := 26700003) (k := 1534178) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8912 : Covers 108793799114757 110490270032897 := ranges rs8912 110389941501953 (prime_of_thm2B (R := 26319013) (k := 1153188) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8928 : Covers 107200047480837 108894127645697 := ranges rs8928 108793799114753 (prime_of_thm2B (R := 25938463) (k := 772638) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8944 : Covers 105601849884677 107300376011777 := ranges rs8944 107200047480833 (prime_of_thm2B (R := 25558483) (k := 392658) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
