module
public import LadderCheck
public import LadderToQuadrillion_L1_75
public import LadderToQuadrillion_L1_76
public import LadderToQuadrillion_L1_77
public import LadderToQuadrillion_L1_78
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1864 : Covers 27320828035077 30620236112897 := merge c9728 c9712 (by decide +kernel)
theorem a1865 : Covers 22531478126597 25824720577537 := merge c9776 c9760 (by decide +kernel)
theorem a1868 : Covers 19332398579717 22631806657537 := merge c9808 c9792 (by decide +kernel)
theorem a1869 : Covers 14539693228037 17836081406977 := merge c9856 c9840 (by decide +kernel)
theorem a1873 : Covers 11343549693957 14640021758977 := merge c9888 c9872 (by decide +kernel)
theorem a1874 : Covers 6543420424197 9843541533697 := merge c9936 c9920 (by decide +kernel)
theorem a1877 : Covers 3348996554757 6643748955137 := merge c9968 c9952 (by decide +kernel)
theorem a1878 : Covers 51602522117 1850917774337 := merge c10016 c10000 (by decide +kernel)
end LadderToQuadrillion
