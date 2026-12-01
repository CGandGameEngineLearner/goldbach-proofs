module
public import LadderCheck
public import LadderToQuadrillion_L2_11
public import LadderToQuadrillion_L2_12
public import LadderToQuadrillion_L2_13
public import LadderToQuadrillion_L3_5
public import LadderToQuadrillion_L3_6
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1485 : Covers 634272058703877 642365682082817 := merge a1484 a1482 (by decide +kernel)
theorem a1489 : Covers 626289585160197 634372387234817 := merge a1488 a1486 (by decide +kernel)
theorem a1500 : Covers 611918347763717 620001695097857 := merge a1499 a1497 (by decide +kernel)
theorem a1505 : Covers 603931218542597 612018676294657 := merge a1504 a1502 (by decide +kernel)
theorem a1509 : Covers 595942705201157 604031547073537 := merge a1508 a1506 (by decide +kernel)
theorem a1515 : Covers 587961280233477 596043033732097 := merge a1514 a1512 (by decide +kernel)
theorem a1519 : Covers 579979519721477 588061608764417 := merge a1518 a1516 (by decide +kernel)
theorem a1524 : Covers 571988867284997 580079848252417 := merge a1523 a1521 (by decide +kernel)
end LadderToQuadrillion
