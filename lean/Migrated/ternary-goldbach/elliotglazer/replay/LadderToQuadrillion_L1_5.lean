module
public import LadderCheck
public import LadderToQuadrillion_L0_5
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c640 : Covers 934524498214917 936223443772417 := ranges rs640 936123115241473 (prime_of_thm2B (R := 223189143) (k := 5085334) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c656 : Covers 932926845878277 934624826745857 := ranges rs656 934524498214913 (prime_of_thm2B (R := 222808003) (k := 4704194) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c672 : Covers 931332213440517 933027174409217 := ranges rs672 932926845878273 (prime_of_thm2B (R := 222427093) (k := 4323284) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c688 : Covers 929733764186117 931432541971457 := ranges rs688 931332213440513 (prime_of_thm2B (R := 222046903) (k := 3943094) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c704 : Covers 928137999286277 929834092717057 := ranges rs704 929733764186113 (prime_of_thm2B (R := 221665803) (k := 3561994) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c720 : Covers 926545296228357 928238327817217 := ranges rs720 928137999286273 (prime_of_thm2B (R := 221285343) (k := 3181534) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c736 : Covers 924948608581637 926645624759297 := ranges rs736 926545296228353 (prime_of_thm2B (R := 220905613) (k := 2801804) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c752 : Covers 923354982776837 925048937112577 := ranges rs752 924948608581633 (prime_of_thm2B (R := 220524933) (k := 2421124) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
