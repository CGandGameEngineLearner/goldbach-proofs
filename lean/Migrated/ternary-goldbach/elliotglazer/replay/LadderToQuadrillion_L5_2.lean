module
public import LadderCheck
public import LadderToQuadrillion_L3_4
public import LadderToQuadrillion_L3_5
public import LadderToQuadrillion_L4_3
public import LadderToQuadrillion_L4_4
public import LadderToQuadrillion_L4_5
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1424 : Covers 736496390766597 750964223763457 := merge a1423 a1419 (by decide +kernel)
theorem a1433 : Covers 720521503178757 736596719297537 := merge a1432 a1428 (by decide +kernel)
theorem a1443 : Covers 704553997565957 720621831709697 := merge a1442 a1438 (by decide +kernel)
theorem a1452 : Covers 688587288870917 704654326096897 := merge a1451 a1447 (by decide +kernel)
theorem a1462 : Covers 674211479683077 688687617401857 := merge a1461 a1457 (by decide +kernel)
theorem a1471 : Covers 658236927639557 674311808214017 := merge a1470 a1466 (by decide +kernel)
theorem a1481 : Covers 642265353551877 658337256170497 := merge a1480 a1476 (by decide +kernel)
theorem a1490 : Covers 626289585160197 642365682082817 := merge a1489 a1485 (by decide +kernel)
end LadderToQuadrillion
