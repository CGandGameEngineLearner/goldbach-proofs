module
public import LadderCheck
public import LadderToQuadrillion_L3_0
public import LadderToQuadrillion_L3_1
public import LadderToQuadrillion_L4_0
public import LadderToQuadrillion_L4_1
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1269 : Covers 985622781100037 1000100512654337 := merge a1268 a1264 (by decide +kernel)
theorem a1278 : Covers 969664251297797 985723109630977 := merge a1277 a1273 (by decide +kernel)
theorem a1288 : Covers 953695277678597 969764579828737 := merge a1287 a1283 (by decide +kernel)
theorem a1297 : Covers 937719299571717 953795606209537 := merge a1296 a1292 (by decide +kernel)
theorem a1307 : Covers 923354982776837 937819628102657 := merge a1306 a1302 (by decide +kernel)
theorem a1316 : Covers 907378081923077 923455311307777 := merge a1315 a1311 (by decide +kernel)
theorem a1326 : Covers 891400677752837 907478410454017 := merge a1325 a1321 (by decide +kernel)
theorem a1335 : Covers 875433214083077 891501006283777 := merge a1334 a1330 (by decide +kernel)
end LadderToQuadrillion
