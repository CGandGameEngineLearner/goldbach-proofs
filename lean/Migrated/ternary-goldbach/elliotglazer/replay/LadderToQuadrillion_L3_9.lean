module
public import LadderCheck
public import LadderToQuadrillion_L1_44
public import LadderToQuadrillion_L1_45
public import LadderToQuadrillion_L1_46
public import LadderToQuadrillion_L1_47
public import LadderToQuadrillion_L1_48
public import LadderToQuadrillion_L2_18
public import LadderToQuadrillion_L2_19
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1614 : Covers 431480941576197 437965420225537 := merge a1613 a1612 (by decide +kernel)
theorem a1617 : Covers 423494441500677 428387307611137 := merge a1616 c5728 (by decide +kernel)
theorem a1622 : Covers 415514694254597 420407140934657 := merge a1621 c5808 (by decide +kernel)
theorem a1626 : Covers 407524293476357 412419466454017 := merge a1625 c5888 (by decide +kernel)
theorem a1632 : Covers 399529153134597 404428604302337 := merge a1631 c5968 (by decide +kernel)
theorem a1636 : Covers 391539968704517 396432037897217 := merge a1635 c6048 (by decide +kernel)
theorem a1641 : Covers 383555985211397 388447425258497 := merge a1640 c6128 (by decide +kernel)
theorem a1645 : Covers 375566591066117 380462015702017 := merge a1644 c6208 (by decide +kernel)
end LadderToQuadrillion
