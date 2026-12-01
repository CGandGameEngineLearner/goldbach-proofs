module
public import LadderCheck
public import LadderToQuadrillion_L1_69
public import LadderToQuadrillion_L1_70
public import LadderToQuadrillion_L1_71
public import LadderToQuadrillion_L1_72
public import LadderToQuadrillion_L1_73
public import LadderToQuadrillion_L2_28
public import LadderToQuadrillion_L2_29
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1809 : Covers 118380468109317 124871909303297 := merge a1808 a1807 (by decide +kernel)
theorem a1812 : Covers 110389941501957 115285324194817 := merge a1811 c8864 (by decide +kernel)
theorem a1817 : Covers 102405454692357 107300376011777 := merge a1816 c8944 (by decide +kernel)
theorem a1821 : Covers 94413921452037 99305529271297 := merge a1820 c9024 (by decide +kernel)
theorem a1827 : Covers 86430021844997 91319826113537 := merge a1826 c9104 (by decide +kernel)
theorem a1831 : Covers 78444905889797 83336933139457 := merge a1830 c9184 (by decide +kernel)
theorem a1836 : Covers 70453624307717 75350684722177 := merge a1835 c9264 (by decide +kernel)
theorem a1840 : Covers 62461755523077 67354789405697 := merge a1839 c9344 (by decide +kernel)
end LadderToQuadrillion
