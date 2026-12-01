module
public import LadderCheck
public import LadderToQuadrillion_L0_2
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c256 : Covers 972857584648197 974548770743297 := ranges rs256 974448442212353 (prime_of_thm2B (R := 232326613) (k := 5834196) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c272 : Covers 971262784438277 972957913179137 := ranges rs272 972857584648193 (prime_of_thm2B (R := 231947323) (k := 5454906) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c288 : Covers 969664251297797 971363112969217 := ranges rs288 971262784438273 (prime_of_thm2B (R := 231567093) (k := 5074676) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c304 : Covers 968069870518277 969764579828737 := ranges rs304 969664251297793 (prime_of_thm2B (R := 231185973) (k := 4693556) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c320 : Covers 966477251346437 968170199049217 := ranges rs320 968069870518273 (prime_of_thm2B (R := 230805843) (k := 4313426) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c336 : Covers 964880857300997 966577579877377 := ranges rs336 966477251346433 (prime_of_thm2B (R := 230426133) (k := 3933716) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c352 : Covers 963286979837957 964981185831937 := ranges rs352 964880857300993 (prime_of_thm2B (R := 230045523) (k := 3553106) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c368 : Covers 961687356178437 963387308368897 := ranges rs368 963286979837953 (prime_of_thm2B (R := 229665513) (k := 3173096) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
