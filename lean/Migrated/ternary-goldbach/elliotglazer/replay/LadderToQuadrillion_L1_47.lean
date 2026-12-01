module
public import LadderCheck
public import LadderToQuadrillion_L0_47
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c6016 : Covers 397931458854917 399629481665537 := ranges rs6016 399529153134593 (prime_of_thm2B (R := 95255173) (k := 2980484) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6032 : Covers 396331709366277 398031787385857 := ranges rs6032 397931458854913 (prime_of_thm2B (R := 94874253) (k := 2599564) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6048 : Covers 394733260111877 396432037897217 := ranges rs6048 396331709366273 (prime_of_thm2B (R := 94492843) (k := 2218154) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6064 : Covers 393135104458757 394833588642817 := ranges rs6064 394733260111873 (prime_of_thm2B (R := 94111743) (k := 1837054) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6080 : Covers 391539968704517 393235432989697 := ranges rs6080 393135104458753 (prime_of_thm2B (R := 93730713) (k := 1456024) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6096 : Covers 389941351677957 391640297235457 := ranges rs6096 391539968704513 (prime_of_thm2B (R := 93350403) (k := 1075714) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6112 : Covers 388347096727557 390041680208897 := ranges rs6112 389941351677953 (prime_of_thm2B (R := 92969263) (k := 694574) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6128 : Covers 386747389181957 388447425258497 := ranges rs6128 388347096727553 (prime_of_thm2B (R := 92589163) (k := 314474) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
