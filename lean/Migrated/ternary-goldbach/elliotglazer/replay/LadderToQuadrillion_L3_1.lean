module
public import LadderCheck
public import LadderToQuadrillion_L1_5
public import LadderToQuadrillion_L1_6
public import LadderToQuadrillion_L1_7
public import LadderToQuadrillion_L1_8
public import LadderToQuadrillion_L1_9
public import LadderToQuadrillion_L2_2
public import LadderToQuadrillion_L2_3
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1302 : Covers 931332213440517 937819628102657 := merge a1301 a1300 (by decide +kernel)
theorem a1305 : Covers 923354982776837 928238327817217 := merge a1304 c720 (by decide +kernel)
theorem a1310 : Covers 915364330340357 920258119197697 := merge a1309 c800 (by decide +kernel)
theorem a1314 : Covers 907378081923077 912270151115777 := merge a1313 c880 (by decide +kernel)
theorem a1320 : Covers 899387974746117 904278617875457 := merge a1319 c960 (by decide +kernel)
theorem a1324 : Covers 891400677752837 896296270160897 := merge a1323 c1040 (by decide +kernel)
theorem a1329 : Covers 883421475766277 888310231458817 := merge a1328 c1120 (by decide +kernel)
theorem a1333 : Covers 875433214083077 880323521668097 := merge a1332 c1200 (by decide +kernel)
end LadderToQuadrillion
