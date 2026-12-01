module
public import LadderCheck
public import LadderToQuadrillion_L1_7
public import LadderToQuadrillion_L1_8
public import LadderToQuadrillion_L1_9
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1318 : Covers 904178289344517 907478410454017 := merge c944 c928 (by decide +kernel)
theorem a1319 : Covers 899387974746117 902682181886977 := merge c992 c976 (by decide +kernel)
theorem a1322 : Covers 896195941629957 899488303277057 := merge c1024 c1008 (by decide +kernel)
theorem a1323 : Covers 891400677752837 894699834172417 := merge c1072 c1056 (by decide +kernel)
theorem a1327 : Covers 888209902927877 891501006283777 := merge c1104 c1088 (by decide +kernel)
theorem a1328 : Covers 883421475766277 886716353995777 := merge c1152 c1136 (by decide +kernel)
theorem a1331 : Covers 880223193137157 883521804297217 := merge c1184 c1168 (by decide +kernel)
theorem a1332 : Covers 875433214083077 878726456534017 := merge c1232 c1216 (by decide +kernel)
end LadderToQuadrillion
