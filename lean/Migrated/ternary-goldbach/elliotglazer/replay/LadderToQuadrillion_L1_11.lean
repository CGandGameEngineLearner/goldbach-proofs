module
public import LadderCheck
public import LadderToQuadrillion_L0_11
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1408 : Covers 857875312279557 859572747887617 := ranges rs1408 859472419356673 (prime_of_thm2B (R := 204914193) (k := 3587600) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1424 : Covers 856278876291077 857975640810497 := ranges rs1424 857875312279553 (prime_of_thm2B (R := 204533413) (k := 3206820) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1440 : Covers 854679462346757 856379204822017 := ranges rs1440 856278876291073 (prime_of_thm2B (R := 204152793) (k := 2826200) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1456 : Covers 853081306693637 854779790877697 := ranges rs1456 854679462346753 (prime_of_thm2B (R := 203771463) (k := 2444870) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1472 : Covers 851482563837957 853181635224577 := ranges rs1472 853081306693633 (prime_of_thm2B (R := 203390433) (k := 2063840) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1488 : Covers 849883988754437 851582892368897 := ranges rs1488 851482563837953 (prime_of_thm2B (R := 203009263) (k := 1682670) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1504 : Covers 848287259164677 849984317285377 := ranges rs1504 849883988754433 (prime_of_thm2B (R := 202628133) (k := 1301540) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1520 : Covers 846689606828037 848387587695617 := ranges rs1520 848287259164673 (prime_of_thm2B (R := 202247443) (k := 920850) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
