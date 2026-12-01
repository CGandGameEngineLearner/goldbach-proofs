module
public import LadderCheck
public import Pilot4096_L4_2
public import Pilot4096_L4_3
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a661 : Covers 99999770686733156357 99999796282222437377 := merge a660 a653 (by decide +kernel)
theorem a676 : Covers 99999745194550362117 99999770787061687297 := merge a675 a668 (by decide +kernel)
theorem a692 : Covers 99999719682192965637 99999745294878893057 := merge a691 a684 (by decide +kernel)
theorem a707 : Covers 99999694166186524677 99999719782521496577 := merge a706 a699 (by decide +kernel)
theorem a724 : Covers 99999668669389996037 99999694266515055617 := merge a723 a716 (by decide +kernel)
theorem a739 : Covers 99999643173012897797 99999668769718526977 := merge a738 a731 (by decide +kernel)
theorem a755 : Covers 99999617680704274437 99999643273341428737 := merge a754 a747 (by decide +kernel)
theorem a770 : Covers 99999592175351365637 99999617781032805377 := merge a769 a762 (by decide +kernel)
end Pilot4096
