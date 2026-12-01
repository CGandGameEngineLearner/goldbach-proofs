module
public import LadderCheck
public import LadderToQuadrillion_L3_8
public import LadderToQuadrillion_L3_9
public import LadderToQuadrillion_L4_7
public import LadderToQuadrillion_L4_8
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1581 : Covers 485762323709957 500238419485697 := merge a1580 a1576 (by decide +kernel)
theorem a1590 : Covers 469798551027717 485862652240897 := merge a1589 a1585 (by decide +kernel)
theorem a1600 : Covers 453827899686917 469898879558657 := merge a1599 a1595 (by decide +kernel)
theorem a1609 : Covers 437865091694597 453928228217857 := merge a1608 a1604 (by decide +kernel)
theorem a1619 : Covers 423494441500677 437965420225537 := merge a1618 a1614 (by decide +kernel)
theorem a1628 : Covers 407524293476357 423594770031617 := merge a1627 a1623 (by decide +kernel)
theorem a1638 : Covers 391539968704517 407624622007297 := merge a1637 a1633 (by decide +kernel)
theorem a1647 : Covers 375566591066117 391640297235457 := merge a1646 a1642 (by decide +kernel)
end LadderToQuadrillion
