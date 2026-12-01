module
public import LadderCheck
public import LadderToQuadrillion_L0_33
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c4224 : Covers 576779978801157 578481315111937 := ranges rs4224 578380986580993 (prime_of_thm2B (R := 137896773) (k := 3679044) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4240 : Covers 575180942344197 576880307332097 := ranges rs4240 576779978801153 (prime_of_thm2B (R := 137515063) (k := 3297334) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4256 : Covers 573583541665797 575281270875137 := ranges rs4256 575180942344193 (prime_of_thm2B (R := 137133823) (k := 2916094) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4272 : Covers 571988867284997 573683870196737 := ranges rs4272 573583541665793 (prime_of_thm2B (R := 136752973) (k := 2535244) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4288 : Covers 570392515182597 572089195815937 := ranges rs4288 571988867284993 (prime_of_thm2B (R := 136372773) (k := 2155044) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4304 : Covers 568795072561157 570492843713537 := ranges rs4304 570392515182593 (prime_of_thm2B (R := 135992173) (k := 1774444) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4320 : Covers 567200230408197 568895401092097 := ranges rs4320 568795072561153 (prime_of_thm2B (R := 135611313) (k := 1393584) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4336 : Covers 565605472141317 567300558939137 := ranges rs4336 567200230408193 (prime_of_thm2B (R := 135231073) (k := 1013344) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
