module
public import LadderCheck
public import Pilot4096_L1_28
public import Pilot4096_L1_29
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a741 : Covers 99999639989200617477 99999643273341428737 := merge c3600 c3584 (by decide +kernel)
theorem a742 : Covers 99999636798551621637 99999640089529148417 := merge c3632 c3616 (by decide +kernel)
theorem a744 : Covers 99999633617423695877 99999636898880152577 := merge c3664 c3648 (by decide +kernel)
theorem a745 : Covers 99999630427697446917 99999633717752226817 := merge c3696 c3680 (by decide +kernel)
theorem a748 : Covers 99999627235119071237 99999630528025977857 := merge c3728 c3712 (by decide +kernel)
theorem a749 : Covers 99999624044637847557 99999627335447602177 := merge c3760 c3744 (by decide +kernel)
theorem a751 : Covers 99999620862796890117 99999624144966378497 := merge c3792 c3776 (by decide +kernel)
theorem a752 : Covers 99999617680704274437 99999620963125421057 := merge c3824 c3808 (by decide +kernel)
end Pilot4096
