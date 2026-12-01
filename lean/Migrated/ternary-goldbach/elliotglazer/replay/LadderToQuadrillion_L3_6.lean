module
public import LadderCheck
public import LadderToQuadrillion_L1_30
public import LadderToQuadrillion_L1_31
public import LadderToQuadrillion_L1_32
public import LadderToQuadrillion_L1_33
public import LadderToQuadrillion_L2_12
public import LadderToQuadrillion_L2_13
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1496 : Covers 619901366566917 626389913691137 := merge a1495 a1494 (by decide +kernel)
theorem a1499 : Covers 611918347763717 616811759133697 := merge a1498 c3840 (by decide +kernel)
theorem a1504 : Covers 603931218542597 608825133229057 := merge a1503 c3920 (by decide +kernel)
theorem a1508 : Covers 595942705201157 600835781026817 := merge a1507 c4000 (by decide +kernel)
theorem a1514 : Covers 587961280233477 592852929995777 := merge a1513 c4080 (by decide +kernel)
theorem a1518 : Covers 579979519721477 584863032534017 := merge a1517 c4160 (by decide +kernel)
theorem a1523 : Covers 571988867284997 576880307332097 := merge a1522 c4240 (by decide +kernel)
theorem a1527 : Covers 564007526203397 568895401092097 := merge a1526 c4320 (by decide +kernel)
end LadderToQuadrillion
