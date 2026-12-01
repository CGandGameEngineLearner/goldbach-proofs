module
public import LadderCheck
public import LadderToQuadrillion_L0_9
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1152 : Covers 883421475766277 885118324171777 := ranges rs1152 885017995640833 (prime_of_thm2B (R := 211004733) (k := 1289532) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1168 : Covers 881821852106757 883521804297217 := ranges rs1168 883421475766273 (prime_of_thm2B (R := 210624093) (k := 908892) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1184 : Covers 880223193137157 881922180637697 := ranges rs1184 881821852106753 (prime_of_thm2B (R := 210242713) (k := 527512) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1200 : Covers 878626128003077 880323521668097 := ranges rs1200 880223193137153 (prime_of_thm2B (R := 209861563) (k := 146362) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1216 : Covers 877027469033477 878726456534017 := ranges rs1216 878626128003073 (prime_of_thm2B (R := 209480793) (k := 8154200) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1232 : Covers 875433214083077 877127797564417 := ranges rs1232 877027469033473 (prime_of_thm2B (R := 209099643) (k := 7773050) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1248 : Covers 873835981176837 875533542614017 := ranges rs1248 875433214083073 (prime_of_thm2B (R := 208719543) (k := 7392950) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1264 : Covers 872241348739077 873936309707777 := ranges rs1264 873835981176833 (prime_of_thm2B (R := 208338733) (k := 7012140) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
