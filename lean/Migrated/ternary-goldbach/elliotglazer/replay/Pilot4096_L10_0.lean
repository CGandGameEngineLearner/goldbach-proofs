module
public import LadderCheck
public import Pilot4096_L9_0
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem gapCover : Covers 99999592175351365637 100000000309694555137 := a774
end Pilot4096
