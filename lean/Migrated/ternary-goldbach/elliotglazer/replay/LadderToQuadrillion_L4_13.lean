module
public import LadderCheck
public import LadderToQuadrillion_L2_29
public import LadderToQuadrillion_L2_30
public import LadderToQuadrillion_L2_31
public import LadderToQuadrillion_L3_14
public import LadderToQuadrillion_L3_15
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1832 : Covers 78444905889797 86530350375937 := merge a1831 a1829 (by decide +kernel)
theorem a1837 : Covers 70453624307717 78545234420737 := merge a1836 a1834 (by decide +kernel)
theorem a1841 : Covers 62461755523077 70553952838657 := merge a1840 a1838 (by decide +kernel)
theorem a1848 : Covers 54470348111877 62562084054017 := merge a1847 a1845 (by decide +kernel)
theorem a1852 : Covers 46489384517637 54570676642817 := merge a1851 a1849 (by decide +kernel)
theorem a1857 : Covers 38502716669957 46589713048577 := merge a1856 a1854 (by decide +kernel)
theorem a1861 : Covers 30519907581957 38603045200897 := merge a1860 a1858 (by decide +kernel)
theorem a1867 : Covers 22531478126597 30620236112897 := merge a1866 a1864 (by decide +kernel)
end LadderToQuadrillion
