module
public import LadderCheck
public import LadderToQuadrillion_L7_0
public import LadderToQuadrillion_L7_1
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1338 : Covers 875433214083077 1000100512654337 := merge a1337 a1299 (by decide +kernel)
theorem a1415 : Covers 750863895232517 875533542614017 := merge a1414 a1376 (by decide +kernel)
theorem a1493 : Covers 626289585160197 750964223763457 := merge a1492 a1454 (by decide +kernel)
theorem a1571 : Covers 500138090954757 626389913691137 := merge a1570 a1531 (by decide +kernel)
theorem a1650 : Covers 375566591066117 500238419485697 := merge a1649 a1611 (by decide +kernel)
theorem a1728 : Covers 249365813788677 375666919597057 := merge a1727 a1688 (by decide +kernel)
theorem a1806 : Covers 124771580772357 249466142319617 := merge a1805 a1767 (by decide +kernel)
theorem a1884 : Covers 51602522117 124871909303297 := merge a1883 a1844 (by decide +kernel)
end LadderToQuadrillion
