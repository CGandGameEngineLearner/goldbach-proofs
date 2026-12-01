module
public import LadderCheck
public import Pilot4096_L0_9
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1152 : Covers 99999883847880671237 99999885539863684097 := ranges rs1152 99999885439535153153 (prime_of_thm2B (R := 23841830596813) (k := 5763275) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1168 : Covers 99999882257400594437 99999883948209202177 := ranges rs1168 99999883847880671233 (prime_of_thm2B (R := 23841830217333) (k := 5383794) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1184 : Covers 99999880664152276997 99999882357729125377 := ranges rs1184 99999882257400594433 (prime_of_thm2B (R := 23841829838133) (k := 5004594) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1200 : Covers 99999879068639035397 99999880764480807937 := ranges rs1200 99999880664152276993 (prime_of_thm2B (R := 23841829458273) (k := 4624734) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1216 : Covers 99999877477571756037 99999879168967566337 := ranges rs1216 99999879068639035393 (prime_of_thm2B (R := 23841829077873) (k := 4244334) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1232 : Covers 99999875882016571397 99999877577900286977 := ranges rs1232 99999877477571756033 (prime_of_thm2B (R := 23841828698533) (k := 3864994) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1248 : Covers 99999874286041956357 99999875982345102337 := ranges rs1248 99999875882016571393 (prime_of_thm2B (R := 23841828318123) (k := 3484583) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1264 : Covers 99999872695394107397 99999874386370487297 := ranges rs1264 99999874286041956353 (prime_of_thm2B (R := 23841827937613) (k := 3104073) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
