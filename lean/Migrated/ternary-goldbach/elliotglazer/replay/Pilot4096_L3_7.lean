module
public import LadderCheck
public import Pilot4096_L2_14
public import Pilot4096_L2_15
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a743 : Covers 99999636798551621637 99999643273341428737 := merge a742 a741 (by decide +kernel)
theorem a746 : Covers 99999630427697446917 99999636898880152577 := merge a745 a744 (by decide +kernel)
theorem a750 : Covers 99999624044637847557 99999630528025977857 := merge a749 a748 (by decide +kernel)
theorem a753 : Covers 99999617680704274437 99999624144966378497 := merge a752 a751 (by decide +kernel)
theorem a758 : Covers 99999611312744169477 99999617781032805377 := merge a757 a756 (by decide +kernel)
theorem a761 : Covers 99999604927922962437 99999611413072700417 := merge a760 a759 (by decide +kernel)
theorem a765 : Covers 99999598549477097477 99999605028251493377 := merge a764 a763 (by decide +kernel)
theorem a768 : Covers 99999592175351365637 99999598649805628417 := merge a767 a766 (by decide +kernel)
end Pilot4096
