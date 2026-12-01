module
public import LadderCheck
public import LadderToQuadrillion_L1_68
public import LadderToQuadrillion_L1_69
public import LadderToQuadrillion_L1_70
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1807 : Covers 121575269466117 124871909303297 := merge c8784 c8768 (by decide +kernel)
theorem a1808 : Covers 118380468109317 121675597997057 := merge c8816 c8800 (by decide +kernel)
theorem a1810 : Covers 115184995663877 118480796640257 := merge c8848 c8832 (by decide +kernel)
theorem a1811 : Covers 110389941501957 113688091288577 := merge c8896 c8880 (by decide +kernel)
theorem a1815 : Covers 107200047480837 110490270032897 := merge c8928 c8912 (by decide +kernel)
theorem a1816 : Covers 102405454692357 105702178415617 := merge c8976 c8960 (by decide +kernel)
theorem a1819 : Covers 99205200740357 102505783223297 := merge c9008 c8992 (by decide +kernel)
theorem a1820 : Covers 94413921452037 97709135225857 := merge c9056 c9040 (by decide +kernel)
end LadderToQuadrillion
