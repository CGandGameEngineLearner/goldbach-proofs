module
public import LadderCheck
public import LadderToQuadrillion_L0_16
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2048 : Covers 793989561188357 795688548688897 := ranges rs2048 795588220157953 (prime_of_thm2B (R := 189683013) (k := 5133636) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2064 : Covers 792389895585797 794089889719297 := ranges rs2064 793989561188353 (prime_of_thm2B (R := 189301863) (k := 4752486) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2080 : Covers 790792662679557 792490224116737 := ranges rs2080 792389895585793 (prime_of_thm2B (R := 188920473) (k := 4371096) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2096 : Covers 789194129539077 790892991210497 := ranges rs2096 790792662679553 (prime_of_thm2B (R := 188539663) (k := 3990286) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2112 : Covers 787598112980997 789294458070017 := ranges rs2112 789194129539073 (prime_of_thm2B (R := 188158543) (k := 3609166) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2128 : Covers 786000418701317 787698441511937 := ranges rs2128 787598112980993 (prime_of_thm2B (R := 187778023) (k := 3228646) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2144 : Covers 784404192428037 786100747232257 := ranges rs2144 786000418701313 (prime_of_thm2B (R := 187397103) (k := 2847726) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2160 : Covers 782806246490117 784504520958977 := ranges rs2160 784404192428033 (prime_of_thm2B (R := 187016533) (k := 2467156) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
