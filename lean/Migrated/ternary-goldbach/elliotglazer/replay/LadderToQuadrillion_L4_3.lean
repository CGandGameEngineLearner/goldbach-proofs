module
public import LadderCheck
public import LadderToQuadrillion_L2_7
public import LadderToQuadrillion_L2_8
public import LadderToQuadrillion_L2_9
public import LadderToQuadrillion_L3_3
public import LadderToQuadrillion_L3_4
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1398 : Covers 774820627218437 782906575021057 := merge a1397 a1395 (by decide +kernel)
theorem a1402 : Covers 766833665769477 774920955749377 := merge a1401 a1399 (by decide +kernel)
theorem a1407 : Covers 758848675643397 766933994300417 := merge a1406 a1404 (by decide +kernel)
theorem a1411 : Covers 750863895232517 758949004174337 := merge a1410 a1408 (by decide +kernel)
theorem a1423 : Covers 736496390766597 744576256828417 := merge a1422 a1420 (by decide +kernel)
theorem a1428 : Covers 728508842115077 736596719297537 := merge a1427 a1425 (by decide +kernel)
theorem a1432 : Covers 720521503178757 728609170646017 := merge a1431 a1429 (by decide +kernel)
theorem a1438 : Covers 712543811141637 720621831709697 := merge a1437 a1435 (by decide +kernel)
end LadderToQuadrillion
