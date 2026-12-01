module
public import LadderCheck
public import LadderToQuadrillion_L1_0
public import LadderToQuadrillion_L1_1
public import LadderToQuadrillion_L1_2
public import LadderToQuadrillion_L1_3
public import LadderToQuadrillion_L1_4
public import LadderToQuadrillion_L2_0
public import LadderToQuadrillion_L2_1
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1264 : Covers 993609784492037 1000100512654337 := merge a1263 a1262 (by decide +kernel)
theorem a1267 : Covers 985622781100037 990510404330497 := merge a1266 c96 (by decide +kernel)
theorem a1272 : Covers 977636029366277 982526966096897 := merge a1271 c176 (by decide +kernel)
theorem a1276 : Covers 969664251297797 974548770743297 := merge a1275 c256 (by decide +kernel)
theorem a1282 : Covers 961687356178437 966577579877377 := merge a1281 c336 (by decide +kernel)
theorem a1286 : Covers 953695277678597 958590115111937 := merge a1285 c416 (by decide +kernel)
theorem a1291 : Covers 945707687084037 950596526662657 := merge a1290 c496 (by decide +kernel)
theorem a1295 : Covers 937719299571717 942614933922817 := merge a1294 c576 (by decide +kernel)
end LadderToQuadrillion
