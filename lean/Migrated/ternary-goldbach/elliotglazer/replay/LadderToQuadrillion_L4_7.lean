module
public import LadderCheck
public import LadderToQuadrillion_L2_15
public import LadderToQuadrillion_L2_16
public import LadderToQuadrillion_L2_17
public import LadderToQuadrillion_L3_7
public import LadderToQuadrillion_L3_8
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1567 : Covers 500138090954757 508221144687617 := merge a1566 a1564 (by decide +kernel)
theorem a1580 : Covers 485762323709957 493848187626497 := merge a1579 a1577 (by decide +kernel)
theorem a1585 : Covers 477777711071237 485862652240897 := merge a1584 a1582 (by decide +kernel)
theorem a1589 : Covers 469798551027717 477878039602177 := merge a1588 a1586 (by decide +kernel)
theorem a1595 : Covers 461812176781317 469898879558657 := merge a1594 a1592 (by decide +kernel)
theorem a1599 : Covers 453827899686917 461912505312257 := merge a1598 a1596 (by decide +kernel)
theorem a1604 : Covers 445843580649477 453928228217857 := merge a1603 a1601 (by decide +kernel)
theorem a1608 : Covers 437865091694597 445943909180417 := merge a1607 a1605 (by decide +kernel)
end LadderToQuadrillion
