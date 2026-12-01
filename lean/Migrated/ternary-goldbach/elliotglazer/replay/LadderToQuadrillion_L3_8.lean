module
public import LadderCheck
public import LadderToQuadrillion_L1_39
public import LadderToQuadrillion_L1_40
public import LadderToQuadrillion_L1_41
public import LadderToQuadrillion_L1_42
public import LadderToQuadrillion_L1_43
public import LadderToQuadrillion_L2_16
public import LadderToQuadrillion_L2_17
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1576 : Covers 493747859095557 500238419485697 := merge a1575 a1574 (by decide +kernel)
theorem a1579 : Covers 485762323709957 490653386269697 := merge a1578 c5104 (by decide +kernel)
theorem a1584 : Covers 477777711071237 482670115808257 := merge a1583 c5184 (by decide +kernel)
theorem a1588 : Covers 469798551027717 474687516435457 := merge a1587 c5264 (by decide +kernel)
theorem a1594 : Covers 461812176781317 466703197398017 := merge a1593 c5344 (by decide +kernel)
theorem a1598 : Covers 453827899686917 458717158695937 := merge a1597 c5424 (by decide +kernel)
theorem a1603 : Covers 445843580649477 450736992019457 := merge a1602 c5504 (by decide +kernel)
theorem a1607 : Covers 437865091694597 442751456633857 := merge a1606 c5584 (by decide +kernel)
end LadderToQuadrillion
