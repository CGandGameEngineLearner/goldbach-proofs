module
public import LadderCheck
public import Pilot4096_L0_22
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2816 : Covers 99999718084876173317 99999719782521496577 := ranges rs2816 99999719682192965633 (prime_of_thm2B (R := 23841791077183) (k := 8186685) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2832 : Covers 99999716489111273477 99999718185204704257 := ranges rs2832 99999718084876173313 (prime_of_thm2B (R := 23841790696353) (k := 7805855) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2848 : Covers 99999714893094715397 99999716589439804417 := ranges rs2848 99999716489111273473 (prime_of_thm2B (R := 23841790315893) (k := 7425395) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2864 : Covers 99999713296323182597 99999714993423246337 := ranges rs2864 99999714893094715393 (prime_of_thm2B (R := 23841789935373) (k := 7044875) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2880 : Covers 99999711702110175237 99999713396651713537 := ranges rs2880 99999713296323182593 (prime_of_thm2B (R := 23841789554673) (k := 6664175) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2896 : Covers 99999710106680819717 99999711802438706177 := ranges rs2896 99999711702110175233 (prime_of_thm2B (R := 23841789174583) (k := 6284085) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2912 : Covers 99999708513684160517 99999710207009350657 := ranges rs2912 99999710106680819713 (prime_of_thm2B (R := 23841788794203) (k := 5903705) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2928 : Covers 99999706920310013957 99999708614012691457 := ranges rs2928 99999708513684160513 (prime_of_thm2B (R := 23841788414403) (k := 5523904) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
