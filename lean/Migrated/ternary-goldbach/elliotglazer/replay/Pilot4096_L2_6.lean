module
public import LadderCheck
public import Pilot4096_L1_12
public import Pilot4096_L1_13
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a614 : Covers 99999844004509253637 99999847288062862337 := merge c1552 c1536 (by decide +kernel)
theorem a615 : Covers 99999840815454093317 99999844104837784577 := merge c1584 c1568 (by decide +kernel)
theorem a617 : Covers 99999837627489452037 99999840915782624257 := merge c1616 c1600 (by decide +kernel)
theorem a618 : Covers 99999834436798513157 99999837727817982977 := merge c1648 c1632 (by decide +kernel)
theorem a621 : Covers 99999831241158295557 99999834537127044097 := merge c1680 c1664 (by decide +kernel)
theorem a622 : Covers 99999828055668293637 99999831341486826497 := merge c1712 c1696 (by decide +kernel)
theorem a624 : Covers 99999824862334943237 99999828155996824577 := merge c1744 c1728 (by decide +kernel)
theorem a625 : Covers 99999821679655124997 99999824962663474177 := merge c1776 c1760 (by decide +kernel)
end Pilot4096
