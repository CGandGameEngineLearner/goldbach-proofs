module
public import LadderCheck
public import Pilot4096_L0_1
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c128 : Covers 99999985876716224517 99999987564588819457 := ranges rs128 99999987464260288513 (prime_of_thm2B (R := 23841854921403) (k := 4922040) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c144 : Covers 99999984279273603077 99999985977044755457 := ranges rs144 99999985876716224513 (prime_of_thm2B (R := 23841854542903) (k := 4543540) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c160 : Covers 99999982682753728517 99999984379602134017 := ranges rs160 99999984279273603073 (prime_of_thm2B (R := 23841854162043) (k := 4162680) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c176 : Covers 99999981087617974277 99999982783082259457 := ranges rs176 99999982682753728513 (prime_of_thm2B (R := 23841853781403) (k := 3782039) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c192 : Covers 99999979491853074437 99999981187946505217 := ranges rs192 99999981087617974273 (prime_of_thm2B (R := 23841853401093) (k := 3401729) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c208 : Covers 99999977896885092357 99999979592181605377 := ranges rs208 99999979491853074433 (prime_of_thm2B (R := 23841853020633) (k := 3021269) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c224 : Covers 99999976301707395077 99999977997213623297 := ranges rs224 99999977896885092353 (prime_of_thm2B (R := 23841852640363) (k := 2640998) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c240 : Covers 99999974707368558597 99999976402035926017 := ranges rs240 99999976301707395073 (prime_of_thm2B (R := 23841852260043) (k := 2260677) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
