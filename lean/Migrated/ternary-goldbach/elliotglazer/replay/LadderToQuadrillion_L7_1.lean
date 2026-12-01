module
public import LadderCheck
public import LadderToQuadrillion_L6_2
public import LadderToQuadrillion_L6_3
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1611 : Covers 437865091694597 500238419485697 := merge a1610 a1591 (by decide +kernel)
theorem a1649 : Covers 375566591066117 437965420225537 := merge a1648 a1629 (by decide +kernel)
theorem a1688 : Covers 313255046152197 375666919597057 := merge a1687 a1668 (by decide +kernel)
theorem a1727 : Covers 249365813788677 313355374683137 := merge a1726 a1707 (by decide +kernel)
theorem a1767 : Covers 187051290918917 249466142319617 := merge a1766 a1747 (by decide +kernel)
theorem a1805 : Covers 124771580772357 187151619449857 := merge a1804 a1785 (by decide +kernel)
theorem a1844 : Covers 62461755523077 124871909303297 := merge a1843 a1824 (by decide +kernel)
theorem a1883 : Covers 51602522117 62562084054017 := merge a1882 a1863 (by decide +kernel)
end LadderToQuadrillion
