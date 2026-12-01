module
public import LadderCheck
public import LadderToQuadrillion_L0_38
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c4864 : Covers 512909956349957 514606972527617 := ranges rs4864 514506643996673 (prime_of_thm2B (R := 122667943) (k := 5227430) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4880 : Covers 511313562304517 513010284880897 := ranges rs4880 512909956349953 (prime_of_thm2B (R := 122287263) (k := 4846750) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4896 : Covers 509716329398277 511413890835457 := ranges rs4896 511313562304513 (prime_of_thm2B (R := 121906653) (k := 4466140) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4912 : Covers 508120816156677 509816657929217 := ranges rs4912 509716329398273 (prime_of_thm2B (R := 121525843) (k := 4085330) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4928 : Covers 506522157187077 508221144687617 := ranges rs4928 508120816156673 (prime_of_thm2B (R := 121145443) (k := 3704930) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4944 : Covers 504928866926597 506622485718017 := ranges rs4944 506522157187073 (prime_of_thm2B (R := 120764293) (k := 3323780) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4960 : Covers 503330837102597 505029195457537 := ranges rs4960 504928866926593 (prime_of_thm2B (R := 120384423) (k := 2943910) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4976 : Covers 501733855854597 503431165633537 := ranges rs4976 503330837102593 (prime_of_thm2B (R := 120003423) (k := 2562910) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
