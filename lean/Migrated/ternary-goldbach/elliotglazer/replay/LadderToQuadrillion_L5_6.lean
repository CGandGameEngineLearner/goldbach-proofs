module
public import LadderCheck
public import LadderToQuadrillion_L3_12
public import LadderToQuadrillion_L3_13
public import LadderToQuadrillion_L4_10
public import LadderToQuadrillion_L4_11
public import LadderToQuadrillion_L4_12
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1737 : Covers 234996086341637 249466142319617 := merge a1736 a1732 (by decide +kernel)
theorem a1746 : Covers 219015075069957 235096414872577 := merge a1745 a1741 (by decide +kernel)
theorem a1756 : Covers 203039138906117 219115403600897 := merge a1755 a1751 (by decide +kernel)
theorem a1765 : Covers 187051290918917 203139467437057 := merge a1764 a1760 (by decide +kernel)
theorem a1775 : Covers 172670280794117 187151619449857 := merge a1774 a1770 (by decide +kernel)
theorem a1784 : Covers 156695686807557 172770609325057 := merge a1783 a1779 (by decide +kernel)
theorem a1794 : Covers 140741141594117 156796015338497 := merge a1793 a1789 (by decide +kernel)
theorem a1803 : Covers 124771580772357 140841470125057 := merge a1802 a1798 (by decide +kernel)
end LadderToQuadrillion
