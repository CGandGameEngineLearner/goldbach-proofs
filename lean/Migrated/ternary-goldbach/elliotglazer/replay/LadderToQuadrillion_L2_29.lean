module
public import LadderCheck
public import LadderToQuadrillion_L1_70
public import LadderToQuadrillion_L1_71
public import LadderToQuadrillion_L1_72
public import LadderToQuadrillion_L1_73
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1825 : Covers 91219497582597 94514249982977 := merge c9088 c9072 (by decide +kernel)
theorem a1826 : Covers 86430021844997 89721502688257 := merge c9136 c9120 (by decide +kernel)
theorem a1829 : Covers 83236604608517 86530350375937 := merge c9168 c9152 (by decide +kernel)
theorem a1830 : Covers 78444905889797 81740077720577 := merge c9216 c9200 (by decide +kernel)
theorem a1834 : Covers 75250356191237 78545234420737 := merge c9248 c9232 (by decide +kernel)
theorem a1835 : Covers 70453624307717 73749257511937 := merge c9296 c9280 (by decide +kernel)
theorem a1838 : Covers 67254460874757 70553952838657 := merge c9328 c9312 (by decide +kernel)
theorem a1839 : Covers 62461755523077 65755375461377 := merge c9376 c9360 (by decide +kernel)
end LadderToQuadrillion
