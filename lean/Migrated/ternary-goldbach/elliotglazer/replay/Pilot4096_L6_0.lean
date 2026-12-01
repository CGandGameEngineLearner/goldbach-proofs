module
public import LadderCheck
public import Pilot4096_L5_0
public import Pilot4096_L5_1
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a550 : Covers 99999949192368750597 100000000309694555137 := merge a549 a534 (by decide +kernel)
theorem a581 : Covers 99999898190135427077 99999949292697281537 := merge a580 a565 (by decide +kernel)
theorem a613 : Covers 99999847187734331397 99999898290463958017 := merge a612 a597 (by decide +kernel)
theorem a644 : Covers 99999796181893906437 99999847288062862337 := merge a643 a628 (by decide +kernel)
theorem a677 : Covers 99999745194550362117 99999796282222437377 := merge a676 a661 (by decide +kernel)
theorem a708 : Covers 99999694166186524677 99999745294878893057 := merge a707 a692 (by decide +kernel)
theorem a740 : Covers 99999643173012897797 99999694266515055617 := merge a739 a724 (by decide +kernel)
theorem a771 : Covers 99999592175351365637 99999643273341428737 := merge a770 a755 (by decide +kernel)
end Pilot4096
