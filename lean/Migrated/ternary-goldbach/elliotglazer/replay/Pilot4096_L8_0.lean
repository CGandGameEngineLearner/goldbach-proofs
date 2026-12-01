module
public import LadderCheck
public import Pilot4096_L7_0
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a646 : Covers 99999796181893906437 100000000309694555137 := merge a645 a582 (by decide +kernel)
theorem a773 : Covers 99999592175351365637 99999796282222437377 := merge a772 a709 (by decide +kernel)
end Pilot4096
