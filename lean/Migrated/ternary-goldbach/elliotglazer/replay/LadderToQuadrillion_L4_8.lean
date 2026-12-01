module
public import LadderCheck
public import LadderToQuadrillion_L2_18
public import LadderToQuadrillion_L2_19
public import LadderToQuadrillion_L2_20
public import LadderToQuadrillion_L3_10
public import LadderToQuadrillion_L3_9
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1618 : Covers 423494441500677 431581270107137 := merge a1617 a1615 (by decide +kernel)
theorem a1623 : Covers 415514694254597 423594770031617 := merge a1622 a1620 (by decide +kernel)
theorem a1627 : Covers 407524293476357 415615022785537 := merge a1626 a1624 (by decide +kernel)
theorem a1633 : Covers 399529153134597 407624622007297 := merge a1632 a1630 (by decide +kernel)
theorem a1637 : Covers 391539968704517 399629481665537 := merge a1636 a1634 (by decide +kernel)
theorem a1642 : Covers 383555985211397 391640297235457 := merge a1641 a1639 (by decide +kernel)
theorem a1646 : Covers 375566591066117 383656313742337 := merge a1645 a1643 (by decide +kernel)
theorem a1657 : Covers 361188642783237 369282014503937 := merge a1656 a1654 (by decide +kernel)
end LadderToQuadrillion
