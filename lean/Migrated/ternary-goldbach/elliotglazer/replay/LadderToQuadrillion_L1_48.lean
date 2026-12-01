module
public import LadderCheck
public import LadderToQuadrillion_L0_48
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c6144 : Covers 385153931149317 386847717712897 := ranges rs6144 386747389181953 (prime_of_thm2B (R := 92207763) (k := 8321682) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6160 : Covers 383555985211397 385254259680257 := ranges rs6160 385153931149313 (prime_of_thm2B (R := 91827853) (k := 7941772) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6176 : Covers 381958332874757 383656313742337 := ranges rs6176 383555985211393 (prime_of_thm2B (R := 91446873) (k := 7560792) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6192 : Covers 380361687171077 382058661405697 := ranges rs6192 381958332874753 (prime_of_thm2B (R := 91065963) (k := 7179882) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6208 : Covers 378761392422917 380462015702017 := ranges rs6208 380361687171073 (prime_of_thm2B (R := 90685293) (k := 6799212) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6224 : Covers 377165627523077 378861720953857 := ranges rs6224 378761392422913 (prime_of_thm2B (R := 90303753) (k := 6417672) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6240 : Covers 375566591066117 377265956054017 := ranges rs6240 377165627523073 (prime_of_thm2B (R := 89923293) (k := 6037212) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6256 : Covers 373973594406917 375666919597057 := ranges rs6256 375566591066113 (prime_of_thm2B (R := 89542053) (k := 5655972) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
