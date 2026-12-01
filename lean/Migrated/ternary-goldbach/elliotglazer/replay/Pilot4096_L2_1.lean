module
public import LadderCheck
public import Pilot4096_L1_2
public import Pilot4096_L1_3
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a535 : Covers 99999971519445860357 99999974807697089537 := merge c272 c256 (by decide +kernel)
theorem a536 : Covers 99999968337017700357 99999971619774391297 := merge c304 c288 (by decide +kernel)
theorem a538 : Covers 99999965142803546117 99999968437346231297 := merge c336 c320 (by decide +kernel)
theorem a539 : Covers 99999961951651233797 99999965243132077057 := merge c368 c352 (by decide +kernel)
theorem a542 : Covers 99999958757269307397 99999962051979764737 := merge c400 c384 (by decide +kernel)
theorem a543 : Covers 99999955571024330757 99999958857597838337 := merge c432 c416 (by decide +kernel)
theorem a545 : Covers 99999952384234094597 99999955671352861697 := merge c464 c448 (by decide +kernel)
theorem a546 : Covers 99999949192368750597 99999952484562625537 := merge c496 c480 (by decide +kernel)
end Pilot4096
