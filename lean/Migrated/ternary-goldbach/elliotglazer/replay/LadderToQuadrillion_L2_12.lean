module
public import LadderCheck
public import LadderToQuadrillion_L1_29
public import LadderToQuadrillion_L1_30
public import LadderToQuadrillion_L1_31
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1494 : Covers 623094028828677 626389913691137 := merge c3760 c3744 (by decide +kernel)
theorem a1495 : Covers 619901366566917 623194357359617 := merge c3792 c3776 (by decide +kernel)
theorem a1497 : Covers 616711430602757 620001695097857 := merge c3824 c3808 (by decide +kernel)
theorem a1498 : Covers 611918347763717 615215490917377 := merge c3872 c3856 (by decide +kernel)
theorem a1502 : Covers 608724804698117 612018676294657 := merge c3904 c3888 (by decide +kernel)
theorem a1503 : Covers 603931218542597 607228655297537 := merge c3952 c3936 (by decide +kernel)
theorem a1506 : Covers 600735452495877 604031547073537 := merge c3984 c3968 (by decide +kernel)
theorem a1507 : Covers 595942705201157 599239345038337 := merge c4032 c4016 (by decide +kernel)
end LadderToQuadrillion
