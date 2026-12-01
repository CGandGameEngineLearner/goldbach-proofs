module
public import LadderCheck
public import Pilot4096_L1_4
public import Pilot4096_L1_5
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a551 : Covers 99999946010905280517 99999949292697281537 := merge c528 c512 (by decide +kernel)
theorem a552 : Covers 99999942820717658117 99999946111233811457 := merge c560 c544 (by decide +kernel)
theorem a554 : Covers 99999939627803738117 99999942921046189057 := merge c592 c576 (by decide +kernel)
theorem a555 : Covers 99999936443991457797 99999939728132269057 := merge c624 c608 (by decide +kernel)
theorem a558 : Covers 99999933255942930437 99999936544319988737 := merge c656 c640 (by decide +kernel)
theorem a559 : Covers 99999930065168105477 99999933356271461377 := merge c688 c672 (by decide +kernel)
theorem a561 : Covers 99999926876658204677 99999930165496636417 := merge c720 c704 (by decide +kernel)
theorem a562 : Covers 99999923688064417797 99999926976986735617 := merge c752 c736 (by decide +kernel)
end Pilot4096
