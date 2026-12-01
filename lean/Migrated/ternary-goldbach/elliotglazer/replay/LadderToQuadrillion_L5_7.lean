module
public import LadderCheck
public import LadderToQuadrillion_L3_14
public import LadderToQuadrillion_L4_12
public import LadderToQuadrillion_L4_13
public import LadderToQuadrillion_L4_14
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1814 : Covers 110389941501957 124871909303297 := merge a1813 a1809 (by decide +kernel)
theorem a1823 : Covers 94413921452037 110490270032897 := merge a1822 a1818 (by decide +kernel)
theorem a1833 : Covers 78444905889797 94514249982977 := merge a1832 a1828 (by decide +kernel)
theorem a1842 : Covers 62461755523077 78545234420737 := merge a1841 a1837 (by decide +kernel)
theorem a1853 : Covers 46489384517637 62562084054017 := merge a1852 a1848 (by decide +kernel)
theorem a1862 : Covers 30519907581957 46589713048577 := merge a1861 a1857 (by decide +kernel)
theorem a1872 : Covers 14539693228037 30620236112897 := merge a1871 a1867 (by decide +kernel)
theorem a1881 : Covers 51602522117 14640021758977 := merge a1880 a1876 (by decide +kernel)
end LadderToQuadrillion
