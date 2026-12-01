module
public import LadderCheck
public import LadderToQuadrillion_L2_31
public import LadderToQuadrillion_L3_15
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1871 : Covers 14539693228037 22631806657537 := merge a1870 a1868 (by decide +kernel)
theorem a1876 : Covers 6543420424197 14640021758977 := merge a1875 a1873 (by decide +kernel)
theorem a1880 : Covers 51602522117 6643748955137 := merge a1879 a1877 (by decide +kernel)
end LadderToQuadrillion
