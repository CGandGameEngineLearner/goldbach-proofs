module
public import LadderCheck
public import Pilot4096_L3_0
public import Pilot4096_L3_1
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a526 : Covers 99999987464260288517 100000000309694555137 := merge a525 a522 (by decide +kernel)
theorem a533 : Covers 99999974707368558597 99999987564588819457 := merge a532 a529 (by decide +kernel)
theorem a541 : Covers 99999961951651233797 99999974807697089537 := merge a540 a537 (by decide +kernel)
theorem a548 : Covers 99999949192368750597 99999962051979764737 := merge a547 a544 (by decide +kernel)
theorem a557 : Covers 99999936443991457797 99999949292697281537 := merge a556 a553 (by decide +kernel)
theorem a564 : Covers 99999923688064417797 99999936544319988737 := merge a563 a560 (by decide +kernel)
theorem a572 : Covers 99999910940022669317 99999923788392948737 := merge a571 a568 (by decide +kernel)
theorem a579 : Covers 99999898190135427077 99999911040351200257 := merge a578 a575 (by decide +kernel)
end Pilot4096
