module
public import LadderCheck
public import Pilot4096_L3_4
public import Pilot4096_L3_5
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a653 : Covers 99999783439514468357 99999796282222437377 := merge a652 a649 (by decide +kernel)
theorem a660 : Covers 99999770686733156357 99999783539842999297 := merge a659 a656 (by decide +kernel)
theorem a668 : Covers 99999757942298509317 99999770787061687297 := merge a667 a664 (by decide +kernel)
theorem a675 : Covers 99999745194550362117 99999758042627040257 := merge a674 a671 (by decide +kernel)
theorem a684 : Covers 99999732437239201797 99999745294878893057 := merge a683 a680 (by decide +kernel)
theorem a691 : Covers 99999719682192965637 99999732537567732737 := merge a690 a687 (by decide +kernel)
theorem a699 : Covers 99999706920310013957 99999719782521496577 := merge a698 a695 (by decide +kernel)
theorem a706 : Covers 99999694166186524677 99999707020638544897 := merge a705 a702 (by decide +kernel)
end Pilot4096
