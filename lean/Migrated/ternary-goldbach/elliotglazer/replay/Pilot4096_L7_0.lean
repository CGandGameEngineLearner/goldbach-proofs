module
public import LadderCheck
public import Pilot4096_L6_0
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a582 : Covers 99999898190135427077 100000000309694555137 := merge a581 a550 (by decide +kernel)
theorem a645 : Covers 99999796181893906437 99999898290463958017 := merge a644 a613 (by decide +kernel)
theorem a709 : Covers 99999694166186524677 99999796282222437377 := merge a708 a677 (by decide +kernel)
theorem a772 : Covers 99999592175351365637 99999694266515055617 := merge a771 a740 (by decide +kernel)
end Pilot4096
