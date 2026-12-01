module
public import LadderCheck
public import LadderToQuadrillion_L1_25
public import LadderToQuadrillion_L1_26
public import LadderToQuadrillion_L1_27
public import LadderToQuadrillion_L1_28
public import LadderToQuadrillion_L2_10
public import LadderToQuadrillion_L2_11
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1457 : Covers 682203222638597 688687617401857 := merge a1456 a1455 (by decide +kernel)
theorem a1460 : Covers 674211479683077 679106233230337 := merge a1459 c3216 (by decide +kernel)
theorem a1465 : Covers 666225105436677 671114490274817 := merge a1464 c3296 (by decide +kernel)
theorem a1469 : Covers 658236927639557 663130464838657 := merge a1468 c3376 (by decide +kernel)
theorem a1475 : Covers 650244891082757 655140189889537 := merge a1474 c3456 (by decide +kernel)
theorem a1479 : Covers 642265353551877 647154444788737 := merge a1478 c3536 (by decide +kernel)
theorem a1484 : Covers 634272058703877 639165428130817 := merge a1483 c3616 (by decide +kernel)
theorem a1488 : Covers 626289585160197 631180941321217 := merge a1487 c3696 (by decide +kernel)
end LadderToQuadrillion
