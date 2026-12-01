module
public import LadderCheck
public import LadderToQuadrillion_L1_49
public import LadderToQuadrillion_L1_50
public import LadderToQuadrillion_L1_51
public import LadderToQuadrillion_L1_52
public import LadderToQuadrillion_L1_53
public import LadderToQuadrillion_L2_20
public import LadderToQuadrillion_L2_21
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1653 : Covers 369181685972997 375666919597057 := merge a1652 a1651 (by decide +kernel)
theorem a1656 : Covers 361188642783237 366087297033217 := merge a1655 c6352 (by decide +kernel)
theorem a1661 : Covers 353198367834117 358092995552257 := merge a1660 c6432 (by decide +kernel)
theorem a1665 : Covers 345213839081477 350101000938497 := merge a1664 c6512 (by decide +kernel)
theorem a1671 : Covers 337220712005637 342115843040257 := merge a1670 c6592 (by decide +kernel)
theorem a1675 : Covers 329230940372997 334122715964417 := merge a1674 c6672 (by decide +kernel)
theorem a1680 : Covers 321247460196357 326138229154817 := merge a1679 c6752 (by decide +kernel)
theorem a1684 : Covers 313255046152197 318153071256577 := merge a1683 c6832 (by decide +kernel)
end LadderToQuadrillion
