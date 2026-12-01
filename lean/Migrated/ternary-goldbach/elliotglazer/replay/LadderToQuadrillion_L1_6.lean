module
public import LadderCheck
public import LadderToQuadrillion_L0_6
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c768 : Covers 921756365750277 923455311307777 := ranges rs768 923354982776833 (prime_of_thm2B (R := 220144983) (k := 2041174) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c784 : Covers 920157790666757 921856694281217 := ranges rs784 921756365750273 (prime_of_thm2B (R := 219763843) (k := 1660034) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c800 : Covers 918559173640197 920258119197697 := ranges rs800 920157790666753 (prime_of_thm2B (R := 219382713) (k := 1278904) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c816 : Covers 916962108506117 918659502171137 := ranges rs816 918559173640193 (prime_of_thm2B (R := 219001573) (k := 897764) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c832 : Covers 915364330340357 917062437037057 := ranges rs832 916962108506113 (prime_of_thm2B (R := 218620803) (k := 516994) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c848 : Covers 913766090801157 915464658871297 := ranges rs848 915364330340353 (prime_of_thm2B (R := 218239863) (k := 136054) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c864 : Covers 912169822584837 913866419332097 := ranges rs864 913766090801153 (prime_of_thm2B (R := 217858813) (k := 8143612) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c880 : Covers 910573764083717 912270151115777 := ranges rs880 912169822584833 (prime_of_thm2B (R := 217478233) (k := 7763032) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
