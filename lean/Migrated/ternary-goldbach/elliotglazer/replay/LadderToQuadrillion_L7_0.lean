module
public import LadderCheck
public import LadderToQuadrillion_L6_0
public import LadderToQuadrillion_L6_1
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1299 : Covers 937719299571717 1000100512654337 := merge a1298 a1279 (by decide +kernel)
theorem a1337 : Covers 875433214083077 937819628102657 := merge a1336 a1317 (by decide +kernel)
theorem a1376 : Covers 813154091139077 875533542614017 := merge a1375 a1356 (by decide +kernel)
theorem a1414 : Covers 750863895232517 813254419670017 := merge a1413 a1394 (by decide +kernel)
theorem a1454 : Covers 688587288870917 750964223763457 := merge a1453 a1434 (by decide +kernel)
theorem a1492 : Covers 626289585160197 688687617401857 := merge a1491 a1472 (by decide +kernel)
theorem a1531 : Covers 564007526203397 626389913691137 := merge a1530 a1511 (by decide +kernel)
theorem a1570 : Covers 500138090954757 564107854734337 := merge a1569 a1550 (by decide +kernel)
end LadderToQuadrillion
