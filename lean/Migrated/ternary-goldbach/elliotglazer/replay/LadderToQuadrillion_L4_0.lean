module
public import LadderCheck
public import LadderToQuadrillion_L2_0
public import LadderToQuadrillion_L2_1
public import LadderToQuadrillion_L2_2
public import LadderToQuadrillion_L3_0
public import LadderToQuadrillion_L3_1
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1268 : Covers 985622781100037 993710113022977 := merge a1267 a1265 (by decide +kernel)
theorem a1273 : Covers 977636029366277 985723109630977 := merge a1272 a1270 (by decide +kernel)
theorem a1277 : Covers 969664251297797 977736357897217 := merge a1276 a1274 (by decide +kernel)
theorem a1283 : Covers 961687356178437 969764579828737 := merge a1282 a1280 (by decide +kernel)
theorem a1287 : Covers 953695277678597 961787684709377 := merge a1286 a1284 (by decide +kernel)
theorem a1292 : Covers 945707687084037 953795606209537 := merge a1291 a1289 (by decide +kernel)
theorem a1296 : Covers 937719299571717 945808015614977 := merge a1295 a1293 (by decide +kernel)
theorem a1306 : Covers 923354982776837 931432541971457 := merge a1305 a1303 (by decide +kernel)
end LadderToQuadrillion
