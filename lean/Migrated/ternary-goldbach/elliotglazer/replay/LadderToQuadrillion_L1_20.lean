module
public import LadderCheck
public import LadderToQuadrillion_L0_20
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2560 : Covers 742879030935557 744576256828417 := ranges rs2560 744475928297473 (prime_of_thm2B (R := 177496893) (k := 1336124) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2576 : Covers 741280497795077 742979359466497 := ranges rs2576 742879030935553 (prime_of_thm2B (R := 177116163) (k := 955394) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2592 : Covers 739686536445957 741380826326017 := ranges rs2592 741280497795073 (prime_of_thm2B (R := 176735043) (k := 574274) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2608 : Covers 738093162299397 739786864976897 := ranges rs2608 739686536445953 (prime_of_thm2B (R := 176355013) (k := 194244) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2624 : Covers 736496390766597 738193490830337 := ranges rs2624 738093162299393 (prime_of_thm2B (R := 175975123) (k := 8202962) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2640 : Covers 734901087240197 736596719297537 := ranges rs2640 736496390766593 (prime_of_thm2B (R := 175594423) (k := 7822262) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2656 : Covers 733301337751557 735001415771137 := ranges rs2656 734901087240193 (prime_of_thm2B (R := 175214073) (k := 7441912) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2672 : Covers 731703811244037 733401666282497 := ranges rs2672 733301337751553 (prime_of_thm2B (R := 174832663) (k := 7060502) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
