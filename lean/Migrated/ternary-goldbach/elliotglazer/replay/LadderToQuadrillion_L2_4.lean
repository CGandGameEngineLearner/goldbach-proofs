module
public import LadderCheck
public import LadderToQuadrillion_L1_10
public import LadderToQuadrillion_L1_11
public import LadderToQuadrillion_L1_12
public import LadderToQuadrillion_L1_9
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1339 : Covers 872241348739077 875533542614017 := merge c1264 c1248 (by decide +kernel)
theorem a1340 : Covers 869049567281157 872341677270017 := merge c1296 c1280 (by decide +kernel)
theorem a1342 : Covers 865852710715397 869149895812097 := merge c1328 c1312 (by decide +kernel)
theorem a1343 : Covers 861068184256517 864357274346497 := merge c1376 c1360 (by decide +kernel)
theorem a1347 : Covers 857875312279557 861168512787457 := merge c1408 c1392 (by decide +kernel)
theorem a1348 : Covers 853081306693637 856379204822017 := merge c1456 c1440 (by decide +kernel)
theorem a1351 : Covers 849883988754437 853181635224577 := merge c1488 c1472 (by decide +kernel)
theorem a1352 : Covers 845090318712837 848387587695617 := merge c1536 c1520 (by decide +kernel)
end LadderToQuadrillion
