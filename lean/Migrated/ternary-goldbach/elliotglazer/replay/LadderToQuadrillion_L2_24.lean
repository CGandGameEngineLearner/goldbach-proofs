module
public import LadderCheck
public import LadderToQuadrillion_L1_58
public import LadderToQuadrillion_L1_59
public import LadderToQuadrillion_L1_60
public import LadderToQuadrillion_L1_61
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1730 : Covers 246170760773637 249466142319617 := merge c7536 c7520 (by decide +kernel)
theorem a1731 : Covers 242978308227077 246271089304577 := merge c7568 c7552 (by decide +kernel)
theorem a1733 : Covers 239784681275397 243078636758017 := merge c7600 c7584 (by decide +kernel)
theorem a1734 : Covers 234996086341637 238291258172417 := merge c7648 c7632 (by decide +kernel)
theorem a1738 : Covers 231801075269637 235096414872577 := merge c7680 c7664 (by decide +kernel)
theorem a1739 : Covers 227005559734277 230301864027137 := merge c7728 c7712 (by decide +kernel)
theorem a1742 : Covers 223806270472197 227105888265217 := merge c7760 c7744 (by decide +kernel)
theorem a1743 : Covers 219015075069957 222309449982977 := merge c7808 c7792 (by decide +kernel)
end LadderToQuadrillion
