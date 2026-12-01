module
public import LadderCheck
public import LadderToQuadrillion_L1_44
public import LadderToQuadrillion_L1_45
public import LadderToQuadrillion_L1_46
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1612 : Covers 434673226350597 437965420225537 := merge c5648 c5632 (by decide +kernel)
theorem a1613 : Covers 431480941576197 434773554881537 := merge c5680 c5664 (by decide +kernel)
theorem a1615 : Covers 428286979080197 431581270107137 := merge c5712 c5696 (by decide +kernel)
theorem a1616 : Covers 423494441500677 426790158590977 := merge c5760 c5744 (by decide +kernel)
theorem a1620 : Covers 420306812403717 423594770031617 := merge c5792 c5776 (by decide +kernel)
theorem a1621 : Covers 415514694254597 418807433389057 := merge c5840 c5824 (by decide +kernel)
theorem a1624 : Covers 412319137923077 415615022785537 := merge c5872 c5856 (by decide +kernel)
theorem a1625 : Covers 407524293476357 410822191604737 := merge c5920 c5904 (by decide +kernel)
end LadderToQuadrillion
