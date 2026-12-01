module
public import LadderCheck
public import Pilot4096_L0_29
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3712 : Covers 99999628830506483717 99999630528025977857 := ranges rs3712 99999630427697446913 (prime_of_thm2B (R := 23841769797253) (k := 3683969) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3728 : Covers 99999627235119071237 99999628930835014657 := ranges rs3728 99999628830506483713 (prime_of_thm2B (R := 23841769416453) (k := 3303169) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3744 : Covers 99999625642667671557 99999627335447602177 := ranges rs3744 99999627235119071233 (prime_of_thm2B (R := 23841769036083) (k := 2922799) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3760 : Covers 99999624044637847557 99999625742996202497 := ranges rs3760 99999625642667671553 (prime_of_thm2B (R := 23841768656413) (k := 2543128) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3776 : Covers 99999622451892846597 99999624144966378497 := ranges rs3776 99999624044637847553 (prime_of_thm2B (R := 23841768275413) (k := 2162127) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3792 : Covers 99999620862796890117 99999622552221377537 := ranges rs3792 99999622451892846593 (prime_of_thm2B (R := 23841767895673) (k := 1782386) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3808 : Covers 99999619270639091717 99999620963125421057 := ranges rs3808 99999620862796890113 (prime_of_thm2B (R := 23841767516803) (k := 1403514) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3824 : Covers 99999617680704274437 99999619370967622657 := ranges rs3824 99999619270639091713 (prime_of_thm2B (R := 23841767137203) (k := 1023911) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
