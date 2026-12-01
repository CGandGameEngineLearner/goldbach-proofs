module
public import LadderCheck
public import LadderToQuadrillion_L2_20
public import LadderToQuadrillion_L2_21
public import LadderToQuadrillion_L2_22
public import LadderToQuadrillion_L3_10
public import LadderToQuadrillion_L3_11
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1662 : Covers 353198367834117 361288971314177 := merge a1661 a1659 (by decide +kernel)
theorem a1666 : Covers 345213839081477 353298696365057 := merge a1665 a1663 (by decide +kernel)
theorem a1672 : Covers 337220712005637 345314167612417 := merge a1671 a1669 (by decide +kernel)
theorem a1676 : Covers 329230940372997 337321040536577 := merge a1675 a1673 (by decide +kernel)
theorem a1681 : Covers 321247460196357 329331268903937 := merge a1680 a1678 (by decide +kernel)
theorem a1685 : Covers 313255046152197 321347788727297 := merge a1684 a1682 (by decide +kernel)
theorem a1692 : Covers 305269636595717 313355374683137 := merge a1691 a1689 (by decide +kernel)
theorem a1696 : Covers 297278229184517 305369965126657 := merge a1695 a1693 (by decide +kernel)
end LadderToQuadrillion
