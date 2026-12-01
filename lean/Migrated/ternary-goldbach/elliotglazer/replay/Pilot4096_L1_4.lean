module
public import LadderCheck
public import Pilot4096_L0_4
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c512 : Covers 99999947604656914437 99999949292697281537 := ranges rs512 99999949192368750593 (prime_of_thm2B (R := 23841845796673) (k := 4185918) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c528 : Covers 99999946010905280517 99999947704985445377 := ranges rs528 99999947604656914433 (prime_of_thm2B (R := 23841845418133) (k := 3807378) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c544 : Covers 99999944414385405957 99999946111233811457 := ranges rs544 99999946010905280513 (prime_of_thm2B (R := 23841845038153) (k := 3427397) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c560 : Covers 99999942820717658117 99999944514713936897 := ranges rs560 99999944414385405953 (prime_of_thm2B (R := 23841844657513) (k := 3046757) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c576 : Covers 99999941222226460677 99999942921046189057 := ranges rs576 99999942820717658113 (prime_of_thm2B (R := 23841844277553) (k := 2666796) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c592 : Covers 99999939627803738117 99999941322554991617 := ranges rs592 99999941222226460673 (prime_of_thm2B (R := 23841843896443) (k := 2285686) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c608 : Covers 99999938039504699397 99999939728132269057 := ranges rs608 99999939627803738113 (prime_of_thm2B (R := 23841843516303) (k := 1905545) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c624 : Covers 99999936443991457797 99999938139833230337 := ranges rs624 99999938039504699393 (prime_of_thm2B (R := 23841843137623) (k := 1526863) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
