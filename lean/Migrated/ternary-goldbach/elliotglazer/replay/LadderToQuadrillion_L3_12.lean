module
public import LadderCheck
public import LadderToQuadrillion_L1_59
public import LadderToQuadrillion_L1_60
public import LadderToQuadrillion_L1_61
public import LadderToQuadrillion_L1_62
public import LadderToQuadrillion_L1_63
public import LadderToQuadrillion_L2_24
public import LadderToQuadrillion_L2_25
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1732 : Covers 242978308227077 249466142319617 := merge a1731 a1730 (by decide +kernel)
theorem a1735 : Covers 234996086341637 239885009806337 := merge a1734 c7616 (by decide +kernel)
theorem a1740 : Covers 227005559734277 231901403800577 := merge a1739 c7696 (by decide +kernel)
theorem a1744 : Covers 219015075069957 223906599003137 := merge a1743 c7776 (by decide +kernel)
theorem a1750 : Covers 211029329969157 215925845124097 := merge a1749 c7856 (by decide +kernel)
theorem a1754 : Covers 203039138906117 207934311883777 := merge a1753 c7936 (by decide +kernel)
theorem a1759 : Covers 195045005197317 199943030301697 := merge a1758 c8016 (by decide +kernel)
theorem a1763 : Covers 187051290918917 191949483795457 := merge a1762 c8096 (by decide +kernel)
end LadderToQuadrillion
