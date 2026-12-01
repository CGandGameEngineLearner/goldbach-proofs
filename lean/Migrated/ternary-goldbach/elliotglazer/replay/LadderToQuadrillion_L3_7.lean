module
public import LadderCheck
public import LadderToQuadrillion_L1_34
public import LadderToQuadrillion_L1_35
public import LadderToQuadrillion_L1_36
public import LadderToQuadrillion_L1_37
public import LadderToQuadrillion_L1_38
public import LadderToQuadrillion_L2_14
public import LadderToQuadrillion_L2_15
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1534 : Covers 556026352893957 560917331567617 := merge a1533 c4400 (by decide +kernel)
theorem a1538 : Covers 548044214894597 552932844758017 := merge a1537 c4480 (by decide +kernel)
theorem a1543 : Covers 540067906977797 544952761967617 := merge a1542 c4560 (by decide +kernel)
theorem a1547 : Covers 532079309750277 536972553348097 := merge a1546 c4640 (by decide +kernel)
theorem a1553 : Covers 524086266560517 528983956120577 := merge a1552 c4720 (by decide +kernel)
theorem a1557 : Covers 516099766484997 520994771690497 := merge a1556 c4800 (by decide +kernel)
theorem a1562 : Covers 508120816156677 513010284880897 := merge a1561 c4880 (by decide +kernel)
theorem a1566 : Covers 500138090954757 505029195457537 := merge a1565 c4960 (by decide +kernel)
end LadderToQuadrillion
