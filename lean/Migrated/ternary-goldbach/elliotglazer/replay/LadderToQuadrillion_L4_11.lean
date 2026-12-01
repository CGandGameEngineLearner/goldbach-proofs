module
public import LadderCheck
public import LadderToQuadrillion_L2_24
public import LadderToQuadrillion_L2_25
public import LadderToQuadrillion_L2_26
public import LadderToQuadrillion_L3_12
public import LadderToQuadrillion_L3_13
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1745 : Covers 219015075069957 227105888265217 := merge a1744 a1742 (by decide +kernel)
theorem a1751 : Covers 211029329969157 219115403600897 := merge a1750 a1748 (by decide +kernel)
theorem a1755 : Covers 203039138906117 211129658500097 := merge a1754 a1752 (by decide +kernel)
theorem a1760 : Covers 195045005197317 203139467437057 := merge a1759 a1757 (by decide +kernel)
theorem a1764 : Covers 187051290918917 195145333728257 := merge a1763 a1761 (by decide +kernel)
theorem a1774 : Covers 172670280794117 180762687824897 := merge a1773 a1771 (by decide +kernel)
theorem a1779 : Covers 164685039009797 172770609325057 := merge a1778 a1776 (by decide +kernel)
theorem a1783 : Covers 156695686807557 164785367540737 := merge a1782 a1780 (by decide +kernel)
end LadderToQuadrillion
