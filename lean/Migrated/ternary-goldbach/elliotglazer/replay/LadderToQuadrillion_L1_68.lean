module
public import LadderCheck
public import LadderToQuadrillion_L0_68
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c8704 : Covers 129562105085957 131261763675137 := ranges rs8704 131161435144193 (prime_of_thm2B (R := 31271323) (k := 6105498) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8720 : Covers 127963823603717 129662433616897 := ranges rs8720 129562105085953 (prime_of_thm2B (R := 30890013) (k := 5724188) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8736 : Covers 126370071969797 128064152134657 := ranges rs8736 127963823603713 (prime_of_thm2B (R := 30508953) (k := 5343128) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8752 : Covers 124771580772357 126470400500737 := ranges rs8752 126370071969793 (prime_of_thm2B (R := 30128973) (k := 4963148) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8768 : Covers 123171789340677 124871909303297 := ranges rs8768 124771580772353 (prime_of_thm2B (R := 29747863) (k := 4582038) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8784 : Covers 121575269466117 123272117871617 := ranges rs8784 123171789340673 (prime_of_thm2B (R := 29366443) (k := 4200618) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8800 : Covers 119979127078917 121675597997057 := ranges rs8800 121575269466113 (prime_of_thm2B (R := 28985803) (k := 3819978) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8816 : Covers 118380468109317 120079455609857 := ranges rs8816 119979127078913 (prime_of_thm2B (R := 28605253) (k := 3439428) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
