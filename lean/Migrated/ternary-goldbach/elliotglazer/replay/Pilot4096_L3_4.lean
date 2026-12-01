module
public import LadderCheck
public import Pilot4096_L2_8
public import Pilot4096_L2_9
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a649 : Covers 99999789811501105157 99999796282222437377 := merge a648 a647 (by decide +kernel)
theorem a652 : Covers 99999783439514468357 99999789911829636097 := merge a651 a650 (by decide +kernel)
theorem a656 : Covers 99999777064382103557 99999783539842999297 := merge a655 a654 (by decide +kernel)
theorem a659 : Covers 99999770686733156357 99999777164710634497 := merge a658 a657 (by decide +kernel)
theorem a664 : Covers 99999764311642734597 99999770787061687297 := merge a663 a662 (by decide +kernel)
theorem a667 : Covers 99999757942298509317 99999764411971265537 := merge a666 a665 (by decide +kernel)
theorem a671 : Covers 99999751575806410757 99999758042627040257 := merge a670 a669 (by decide +kernel)
theorem a674 : Covers 99999745194550362117 99999751676134941697 := merge a673 a672 (by decide +kernel)
end Pilot4096
