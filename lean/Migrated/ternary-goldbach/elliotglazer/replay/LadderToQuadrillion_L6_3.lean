module
public import LadderCheck
public import LadderToQuadrillion_L5_6
public import LadderToQuadrillion_L5_7
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1747 : Covers 219015075069957 249466142319617 := merge a1746 a1737 (by decide +kernel)
theorem a1766 : Covers 187051290918917 219115403600897 := merge a1765 a1756 (by decide +kernel)
theorem a1785 : Covers 156695686807557 187151619449857 := merge a1784 a1775 (by decide +kernel)
theorem a1804 : Covers 124771580772357 156796015338497 := merge a1803 a1794 (by decide +kernel)
theorem a1824 : Covers 94413921452037 124871909303297 := merge a1823 a1814 (by decide +kernel)
theorem a1843 : Covers 62461755523077 94514249982977 := merge a1842 a1833 (by decide +kernel)
theorem a1863 : Covers 30519907581957 62562084054017 := merge a1862 a1853 (by decide +kernel)
theorem a1882 : Covers 51602522117 30620236112897 := merge a1881 a1872 (by decide +kernel)
end LadderToQuadrillion
