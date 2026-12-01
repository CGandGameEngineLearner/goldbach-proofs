module
public import LadderCheck
public import LadderToQuadrillion_L1_66
public import LadderToQuadrillion_L1_67
public import LadderToQuadrillion_L1_68
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1786 : Covers 153506925248517 156796015338497 := merge c8464 c8448 (by decide +kernel)
theorem a1787 : Covers 148720972726277 152013879632897 := merge c8512 c8496 (by decide +kernel)
theorem a1790 : Covers 145527932977157 148821301257217 := merge c8544 c8528 (by decide +kernel)
theorem a1791 : Covers 140741141594117 144032916038657 := merge c8592 c8576 (by decide +kernel)
theorem a1795 : Covers 137544830287877 140841470125057 := merge c8624 c8608 (by decide +kernel)
theorem a1796 : Covers 132755019005957 136049393918977 := merge c8672 c8656 (by decide +kernel)
theorem a1799 : Covers 129562105085957 132855347536897 := merge c8704 c8688 (by decide +kernel)
theorem a1800 : Covers 124771580772357 128064152134657 := merge c8752 c8736 (by decide +kernel)
end LadderToQuadrillion
