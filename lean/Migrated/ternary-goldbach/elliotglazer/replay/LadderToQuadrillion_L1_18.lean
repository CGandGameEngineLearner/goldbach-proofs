module
public import LadderCheck
public import LadderToQuadrillion_L0_18
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2304 : Covers 768431318106117 770128040682497 := ranges rs2304 770027712151553 (prime_of_thm2B (R := 183588913) (k := 7428144) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2320 : Covers 766833665769477 768531646637057 := ranges rs2320 768431318106113 (prime_of_thm2B (R := 183208303) (k := 7047534) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2336 : Covers 765233371021317 766933994300417 := ranges rs2336 766833665769473 (prime_of_thm2B (R := 182827393) (k := 6666624) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2352 : Covers 763636809203717 765333699552257 := ranges rs2352 765233371021313 (prime_of_thm2B (R := 182445853) (k := 6285084) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2368 : Covers 762041044303877 763737137734657 := ranges rs2368 763636809203713 (prime_of_thm2B (R := 182065203) (k := 5904434) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2384 : Covers 760445321347077 762141372834817 := ranges rs2384 762041044303873 (prime_of_thm2B (R := 181684743) (k := 5523974) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2400 : Covers 758848675643397 760545649878017 := ranges rs2400 760445321347073 (prime_of_thm2B (R := 181304293) (k := 5143524) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2416 : Covers 757252868800517 758949004174337 := ranges rs2416 758848675643393 (prime_of_thm2B (R := 180923623) (k := 4762854) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
