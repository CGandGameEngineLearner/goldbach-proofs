module
public import LadderCheck
public import LadderToQuadrillion_L0_58
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c7424 : Covers 257352649408517 259050630276097 := ranges rs7424 258950301745153 (prime_of_thm2B (R := 61738563) (k := 3018306) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7440 : Covers 255754661527557 257452977939457 := ranges rs7440 257352649408513 (prime_of_thm2B (R := 61357653) (k := 2637396) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7456 : Covers 254156002557957 255854990058497 := ranges rs7456 255754661527553 (prime_of_thm2B (R := 60976663) (k := 2256406) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7472 : Covers 252560573202437 254256331088897 := ranges rs7472 254156002557953 (prime_of_thm2B (R := 60595513) (k := 1875256) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7488 : Covers 250963591954437 252660901733377 := ranges rs7488 252560573202433 (prime_of_thm2B (R := 60215133) (k := 1494876) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7504 : Covers 249365813788677 251063920485377 := ranges rs7504 250963591954433 (prime_of_thm2B (R := 59834383) (k := 1114126) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7520 : Covers 247768496996357 249466142319617 := ranges rs7520 249365813788673 (prime_of_thm2B (R := 59453443) (k := 733186) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7536 : Covers 246170760773637 247868825527297 := ranges rs7536 247768496996353 (prime_of_thm2B (R := 59072613) (k := 352356) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
