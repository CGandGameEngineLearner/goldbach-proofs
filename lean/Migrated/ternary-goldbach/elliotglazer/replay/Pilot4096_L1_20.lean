module
public import LadderCheck
public import Pilot4096_L0_20
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2560 : Covers 99999743604825260037 99999745294878893057 := ranges rs2560 99999745194550362113 (prime_of_thm2B (R := 23841797159803) (k := 5880697) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2576 : Covers 99999742010905853957 99999743705153790977 := ranges rs2576 99999743604825260033 (prime_of_thm2B (R := 23841796780783) (k := 5501676) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2592 : Covers 99999740413127688197 99999742111234384897 := ranges rs2592 99999742010905853953 (prime_of_thm2B (R := 23841796400763) (k := 5121656) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2608 : Covers 99999738821137661957 99999740513456219137 := ranges rs2608 99999740413127688193 (prime_of_thm2B (R := 23841796019823) (k := 4740716) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2624 : Covers 99999737227386028037 99999738921466192897 := ranges rs2624 99999738821137661953 (prime_of_thm2B (R := 23841795640263) (k := 4361156) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2640 : Covers 99999735631746957317 99999737327714558977 := ranges rs2640 99999737227386028033 (prime_of_thm2B (R := 23841795260283) (k := 3981176) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2656 : Covers 99999734031997468677 99999735732075488257 := ranges rs2656 99999735631746957313 (prime_of_thm2B (R := 23841794879853) (k := 3600745) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2672 : Covers 99999732437239201797 99999734132325999617 := ranges rs2672 99999734031997468673 (prime_of_thm2B (R := 23841794498443) (k := 3219335) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
