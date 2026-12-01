module
public import LadderCheck
public import LadderToQuadrillion_L5_4
public import LadderToQuadrillion_L5_5
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1591 : Covers 469798551027717 500238419485697 := merge a1590 a1581 (by decide +kernel)
theorem a1610 : Covers 437865091694597 469898879558657 := merge a1609 a1600 (by decide +kernel)
theorem a1629 : Covers 407524293476357 437965420225537 := merge a1628 a1619 (by decide +kernel)
theorem a1648 : Covers 375566591066117 407624622007297 := merge a1647 a1638 (by decide +kernel)
theorem a1668 : Covers 345213839081477 375666919597057 := merge a1667 a1658 (by decide +kernel)
theorem a1687 : Covers 313255046152197 345314167612417 := merge a1686 a1677 (by decide +kernel)
theorem a1707 : Covers 281313701527557 313355374683137 := merge a1706 a1697 (by decide +kernel)
theorem a1726 : Covers 249365813788677 281414030058497 := merge a1725 a1716 (by decide +kernel)
end LadderToQuadrillion
