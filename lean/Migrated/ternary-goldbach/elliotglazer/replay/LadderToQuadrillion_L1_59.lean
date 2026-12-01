module
public import LadderCheck
public import LadderToQuadrillion_L0_59
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c7552 : Covers 244573192323077 246271089304577 := ranges rs7552 246170760773633 (prime_of_thm2B (R := 58691683) (k := 8360034) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7568 : Covers 242978308227077 244673520854017 := ranges rs7568 244573192323073 (prime_of_thm2B (R := 58310793) (k := 7979144) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7584 : Covers 241380404232197 243078636758017 := ranges rs7584 242978308227073 (prime_of_thm2B (R := 57930543) (k := 7598894) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7600 : Covers 239784681275397 241480732763137 := ranges rs7600 241380404232193 (prime_of_thm2B (R := 57549573) (k := 7217924) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7616 : Covers 238190929641477 239885009806337 := ranges rs7616 239784681275393 (prime_of_thm2B (R := 57169123) (k := 6837474) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7632 : Covers 236592773988357 238291258172417 := ranges rs7632 238190929641473 (prime_of_thm2B (R := 56789143) (k := 6457494) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7648 : Covers 234996086341637 236693102519297 := ranges rs7648 236592773988353 (prime_of_thm2B (R := 56408113) (k := 6076464) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7664 : Covers 233400866701317 235096414872577 := ranges rs7664 234996086341633 (prime_of_thm2B (R := 56027433) (k := 5695784) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
