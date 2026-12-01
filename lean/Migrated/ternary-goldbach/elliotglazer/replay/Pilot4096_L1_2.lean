module
public import LadderCheck
public import Pilot4096_L0_2
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c256 : Covers 99999973114497728517 99999974807697089537 := ranges rs256 99999974707368558593 (prime_of_thm2B (R := 23841851879923) (k := 1880556) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c272 : Covers 99999971519445860357 99999973214826259457 := ranges rs272 99999973114497728513 (prime_of_thm2B (R := 23841851500153) (k := 1500785) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c288 : Covers 99999969925442568197 99999971619774391297 := ranges rs288 99999971519445860353 (prime_of_thm2B (R := 23841851119863) (k := 1120492) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c304 : Covers 99999968337017700357 99999970025771099137 := ranges rs304 99999969925442568193 (prime_of_thm2B (R := 23841850739823) (k := 740447) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c320 : Covers 99999966739826737157 99999968437346231297 := ranges rs320 99999968337017700353 (prime_of_thm2B (R := 23841850361113) (k := 361721) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c336 : Covers 99999965142803546117 99999966840155268097 := ranges rs336 99999966739826737153 (prime_of_thm2B (R := 23841849980313) (k := 8369559) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c352 : Covers 99999963548842196997 99999965243132077057 := ranges rs352 99999965142803546113 (prime_of_thm2B (R := 23841849599553) (k := 7988799) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c368 : Covers 99999961951651233797 99999963649170727937 := ranges rs368 99999963548842196993 (prime_of_thm2B (R := 23841849219523) (k := 7608769) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
