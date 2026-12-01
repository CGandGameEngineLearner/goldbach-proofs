module
public import LadderCheck
public import LadderToQuadrillion_L2_10
public import LadderToQuadrillion_L2_11
public import LadderToQuadrillion_L2_9
public import LadderToQuadrillion_L3_4
public import LadderToQuadrillion_L3_5
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1442 : Covers 704553997565957 712644139672577 := merge a1441 a1439 (by decide +kernel)
theorem a1447 : Covers 696572404826117 704654326096897 := merge a1446 a1444 (by decide +kernel)
theorem a1451 : Covers 688587288870917 696672733357057 := merge a1450 a1448 (by decide +kernel)
theorem a1461 : Covers 674211479683077 682303551169537 := merge a1460 a1458 (by decide +kernel)
theorem a1466 : Covers 666225105436677 674311808214017 := merge a1465 a1463 (by decide +kernel)
theorem a1470 : Covers 658236927639557 666325433967617 := merge a1469 a1467 (by decide +kernel)
theorem a1476 : Covers 650244891082757 658337256170497 := merge a1475 a1473 (by decide +kernel)
theorem a1480 : Covers 642265353551877 650345219613697 := merge a1479 a1477 (by decide +kernel)
end LadderToQuadrillion
