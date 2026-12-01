module
public import LadderCheck
public import LadderToQuadrillion_L3_6
public import LadderToQuadrillion_L4_5
public import LadderToQuadrillion_L4_6
public import LadderToQuadrillion_L4_7
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1501 : Covers 611918347763717 626389913691137 := merge a1500 a1496 (by decide +kernel)
theorem a1510 : Covers 595942705201157 612018676294657 := merge a1509 a1505 (by decide +kernel)
theorem a1520 : Covers 579979519721477 596043033732097 := merge a1519 a1515 (by decide +kernel)
theorem a1529 : Covers 564007526203397 580079848252417 := merge a1528 a1524 (by decide +kernel)
theorem a1540 : Covers 548044214894597 564107854734337 := merge a1539 a1535 (by decide +kernel)
theorem a1549 : Covers 532079309750277 548144543425537 := merge a1548 a1544 (by decide +kernel)
theorem a1559 : Covers 516099766484997 532179638281217 := merge a1558 a1554 (by decide +kernel)
theorem a1568 : Covers 500138090954757 516200095015937 := merge a1567 a1563 (by decide +kernel)
end LadderToQuadrillion
