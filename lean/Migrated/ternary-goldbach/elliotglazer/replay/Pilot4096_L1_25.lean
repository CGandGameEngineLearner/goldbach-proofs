module
public import LadderCheck
public import Pilot4096_L0_25
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3200 : Covers 99999679830600712197 99999681523422585857 := ranges rs3200 99999681423094054913 (prime_of_thm2B (R := 23841781955503) (k := 7453613) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3216 : Covers 99999678238065426437 99999679930929243137 := ranges rs3216 99999679830600712193 (prime_of_thm2B (R := 23841781575823) (k := 7073933) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3232 : Covers 99999676646830374917 99999678338393957377 := ranges rs3232 99999678238065426433 (prime_of_thm2B (R := 23841781196133) (k := 6694243) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3248 : Covers 99999675049555525637 99999676747158905857 := ranges rs3248 99999676646830374913 (prime_of_thm2B (R := 23841780816753) (k := 6314863) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3264 : Covers 99999673457104125957 99999675149884056577 := ranges rs3264 99999675049555525633 (prime_of_thm2B (R := 23841780435933) (k := 5934043) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3280 : Covers 99999671862345859077 99999673557432656897 := ranges rs3280 99999673457104125953 (prime_of_thm2B (R := 23841780056263) (k := 5554372) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3296 : Covers 99999670270565548037 99999671962674390017 := ranges rs3296 99999671862345859073 (prime_of_thm2B (R := 23841779676043) (k := 5174152) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3312 : Covers 99999668669389996037 99999670370894078977 := ranges rs3312 99999670270565548033 (prime_of_thm2B (R := 23841779296533) (k := 4794642) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
