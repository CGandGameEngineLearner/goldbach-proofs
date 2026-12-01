module
public import LadderCheck
public import LadderToQuadrillion_L1_0
public import LadderToQuadrillion_L1_1
public import LadderToQuadrillion_L1_2
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1262 : Covers 996802992013317 1000100512654337 := merge c16 c0 (by decide +kernel)
theorem a1263 : Covers 993609784492037 996903320544257 := merge c48 c32 (by decide +kernel)
theorem a1265 : Covers 990410075799557 993710113022977 := merge c80 c64 (by decide +kernel)
theorem a1266 : Covers 985622781100037 988912374506497 := merge c128 c112 (by decide +kernel)
theorem a1270 : Covers 982426637565957 985723109630977 := merge c160 c144 (by decide +kernel)
theorem a1271 : Covers 977636029366277 980928642671617 := merge c208 c192 (by decide +kernel)
theorem a1274 : Covers 974448442212357 977736357897217 := merge c240 c224 (by decide +kernel)
theorem a1275 : Covers 969664251297797 972957913179137 := merge c288 c272 (by decide +kernel)
end LadderToQuadrillion
