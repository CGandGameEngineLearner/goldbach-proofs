module
public import LadderCheck
public import LadderToQuadrillion_L5_2
public import LadderToQuadrillion_L5_3
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1434 : Covers 720521503178757 750964223763457 := merge a1433 a1424 (by decide +kernel)
theorem a1453 : Covers 688587288870917 720621831709697 := merge a1452 a1443 (by decide +kernel)
theorem a1472 : Covers 658236927639557 688687617401857 := merge a1471 a1462 (by decide +kernel)
theorem a1491 : Covers 626289585160197 658337256170497 := merge a1490 a1481 (by decide +kernel)
theorem a1511 : Covers 595942705201157 626389913691137 := merge a1510 a1501 (by decide +kernel)
theorem a1530 : Covers 564007526203397 596043033732097 := merge a1529 a1520 (by decide +kernel)
theorem a1550 : Covers 532079309750277 564107854734337 := merge a1549 a1540 (by decide +kernel)
theorem a1569 : Covers 500138090954757 532179638281217 := merge a1568 a1559 (by decide +kernel)
end LadderToQuadrillion
