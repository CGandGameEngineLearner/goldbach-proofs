module
public import LadderCheck
public import LadderToQuadrillion_L2_2
public import LadderToQuadrillion_L2_3
public import LadderToQuadrillion_L2_4
public import LadderToQuadrillion_L3_1
public import LadderToQuadrillion_L3_2
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1311 : Covers 915364330340357 923455311307777 := merge a1310 a1308 (by decide +kernel)
theorem a1315 : Covers 907378081923077 915464658871297 := merge a1314 a1312 (by decide +kernel)
theorem a1321 : Covers 899387974746117 907478410454017 := merge a1320 a1318 (by decide +kernel)
theorem a1325 : Covers 891400677752837 899488303277057 := merge a1324 a1322 (by decide +kernel)
theorem a1330 : Covers 883421475766277 891501006283777 := merge a1329 a1327 (by decide +kernel)
theorem a1334 : Covers 875433214083077 883521804297217 := merge a1333 a1331 (by decide +kernel)
theorem a1345 : Covers 861068184256517 869149895812097 := merge a1344 a1342 (by decide +kernel)
theorem a1350 : Covers 853081306693637 861168512787457 := merge a1349 a1347 (by decide +kernel)
end LadderToQuadrillion
