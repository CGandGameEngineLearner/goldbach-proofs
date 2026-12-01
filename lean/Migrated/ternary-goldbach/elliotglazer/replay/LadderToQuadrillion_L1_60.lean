module
public import LadderCheck
public import LadderToQuadrillion_L0_60
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c7680 : Covers 231801075269637 233501195232257 := ranges rs7680 233400866701313 (prime_of_thm2B (R := 55647103) (k := 5315454) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7696 : Covers 230201535496197 231901403800577 := ranges rs7696 231801075269633 (prime_of_thm2B (R := 55265683) (k := 4934034) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7712 : Covers 228602834583557 230301864027137 := ranges rs7712 230201535496193 (prime_of_thm2B (R := 54884323) (k := 4552674) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7728 : Covers 227005559734277 228703163114497 := ranges rs7728 228602834583553 (prime_of_thm2B (R := 54503163) (k := 4171514) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7744 : Covers 225406061903877 227105888265217 := ranges rs7744 227005559734273 (prime_of_thm2B (R := 54122343) (k := 3790694) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7760 : Covers 223806270472197 225506390434817 := ranges rs7760 225406061903873 (prime_of_thm2B (R := 53740993) (k := 3409344) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7776 : Covers 222209121452037 223906599003137 := ranges rs7776 223806270472193 (prime_of_thm2B (R := 53359573) (k := 3027924) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7792 : Covers 220612349919237 222309449982977 := ranges rs7792 222209121452033 (prime_of_thm2B (R := 52978783) (k := 2647134) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
