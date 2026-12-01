module
public import LadderCheck
public import LadderToQuadrillion_L1_73
public import LadderToQuadrillion_L1_74
public import LadderToQuadrillion_L1_75
public import LadderToQuadrillion_L1_76
public import LadderToQuadrillion_L1_77
public import LadderToQuadrillion_L1_78
public import LadderToQuadrillion_L2_30
public import LadderToQuadrillion_L2_31
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1847 : Covers 54470348111877 59364975830017 := merge a1846 c9424 (by decide +kernel)
theorem a1851 : Covers 46489384517637 51382628115457 := merge a1850 c9504 (by decide +kernel)
theorem a1856 : Covers 38502716669957 43397302445057 := merge a1855 c9584 (by decide +kernel)
theorem a1860 : Covers 30519907581957 35411557344257 := merge a1859 c9664 (by decide +kernel)
theorem a1866 : Covers 22531478126597 27421156566017 := merge a1865 c9744 (by decide +kernel)
theorem a1870 : Covers 14539693228037 19432727110657 := merge a1869 c9824 (by decide +kernel)
theorem a1875 : Covers 6543420424197 11443878224897 := merge a1874 c9904 (by decide +kernel)
theorem a1879 : Covers 51602522117 3449325085697 := merge a1878 c9984 (by decide +kernel)
end LadderToQuadrillion
