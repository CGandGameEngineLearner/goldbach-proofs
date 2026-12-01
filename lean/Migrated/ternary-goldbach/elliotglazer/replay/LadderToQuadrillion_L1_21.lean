module
public import LadderCheck
public import LadderToQuadrillion_L0_21
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2688 : Covers 730103222894597 731804139774977 := ranges rs2688 731703811244033 (prime_of_thm2B (R := 174451783) (k := 6679622) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2704 : Covers 728508842115077 730203551425537 := ranges rs2704 730103222894593 (prime_of_thm2B (R := 174070173) (k := 6298012) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2720 : Covers 726911063949317 728609170646017 := ranges rs2720 728508842115073 (prime_of_thm2B (R := 173690043) (k := 5917882) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2736 : Covers 725314208530437 727011392480257 := ranges rs2736 726911063949313 (prime_of_thm2B (R := 173309103) (k := 5536942) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2752 : Covers 723718779174917 725414537061377 := ranges rs2752 725314208530433 (prime_of_thm2B (R := 172928383) (k := 5156222) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2768 : Covers 722120497692677 723819107705857 := ranges rs2768 723718779174913 (prime_of_thm2B (R := 172548003) (k := 4775842) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2784 : Covers 720521503178757 722220826223617 := ranges rs2784 722120497692673 (prime_of_thm2B (R := 172166943) (k := 4394782) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2800 : Covers 718929009836037 720621831709697 := ranges rs2800 720521503178753 (prime_of_thm2B (R := 171785713) (k := 4013552) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
