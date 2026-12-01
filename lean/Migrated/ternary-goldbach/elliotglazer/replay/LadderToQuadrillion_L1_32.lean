module
public import LadderCheck
public import LadderToQuadrillion_L0_32
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c4096 : Covers 589557045133317 591254103254017 := ranges rs4096 591153774723073 (prime_of_thm2B (R := 140942043) (k := 6724314) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4112 : Covers 587961280233477 589657373664257 := ranges rs4112 589557045133313 (prime_of_thm2B (R := 140561353) (k := 6343624) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4128 : Covers 586361824346117 588061608764417 := ranges rs4128 587961280233473 (prime_of_thm2B (R := 140180893) (k := 5963164) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4144 : Covers 584762704003077 586462152877057 := ranges rs4144 586361824346113 (prime_of_thm2B (R := 139799553) (k := 5581824) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4160 : Covers 583170168717317 584863032534017 := ranges rs4160 584762704003073 (prime_of_thm2B (R := 139418293) (k := 5200564) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4176 : Covers 581577801203717 583270497248257 := ranges rs4176 583170168717313 (prime_of_thm2B (R := 139038603) (k := 4820874) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4192 : Covers 579979519721477 581678129734657 := ranges rs4192 581577801203713 (prime_of_thm2B (R := 138658953) (k := 4441224) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4208 : Covers 578380986580997 580079848252417 := ranges rs4208 579979519721473 (prime_of_thm2B (R := 138277893) (k := 4060164) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
