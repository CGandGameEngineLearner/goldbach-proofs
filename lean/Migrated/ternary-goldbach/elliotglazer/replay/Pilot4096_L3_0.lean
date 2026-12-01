module
public import LadderCheck
public import Pilot4096_L2_0
public import Pilot4096_L2_1
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a522 : Covers 99999993833646456837 100000000309694555137 := merge a521 a520 (by decide +kernel)
theorem a525 : Covers 99999987464260288517 99999993933974987777 := merge a524 a523 (by decide +kernel)
theorem a529 : Covers 99999981087617974277 99999987564588819457 := merge a528 a527 (by decide +kernel)
theorem a532 : Covers 99999974707368558597 99999981187946505217 := merge a531 a530 (by decide +kernel)
theorem a537 : Covers 99999968337017700357 99999974807697089537 := merge a536 a535 (by decide +kernel)
theorem a540 : Covers 99999961951651233797 99999968437346231297 := merge a539 a538 (by decide +kernel)
theorem a544 : Covers 99999955571024330757 99999962051979764737 := merge a543 a542 (by decide +kernel)
theorem a547 : Covers 99999949192368750597 99999955671352861697 := merge a546 a545 (by decide +kernel)
end Pilot4096
