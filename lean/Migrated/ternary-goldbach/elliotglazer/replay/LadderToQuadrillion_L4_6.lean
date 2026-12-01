module
public import LadderCheck
public import LadderToQuadrillion_L2_13
public import LadderToQuadrillion_L2_14
public import LadderToQuadrillion_L2_15
public import LadderToQuadrillion_L3_6
public import LadderToQuadrillion_L3_7
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1528 : Covers 564007526203397 572089195815937 := merge a1527 a1525 (by decide +kernel)
theorem a1535 : Covers 556026352893957 564107854734337 := merge a1534 a1532 (by decide +kernel)
theorem a1539 : Covers 548044214894597 556126681424897 := merge a1538 a1536 (by decide +kernel)
theorem a1544 : Covers 540067906977797 548144543425537 := merge a1543 a1541 (by decide +kernel)
theorem a1548 : Covers 532079309750277 540168235508737 := merge a1547 a1545 (by decide +kernel)
theorem a1554 : Covers 524086266560517 532179638281217 := merge a1553 a1551 (by decide +kernel)
theorem a1558 : Covers 516099766484997 524186595091457 := merge a1557 a1555 (by decide +kernel)
theorem a1563 : Covers 508120816156677 516200095015937 := merge a1562 a1560 (by decide +kernel)
end LadderToQuadrillion
