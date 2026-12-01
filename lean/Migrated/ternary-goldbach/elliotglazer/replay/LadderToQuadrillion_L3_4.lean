module
public import LadderCheck
public import LadderToQuadrillion_L1_20
public import LadderToQuadrillion_L1_21
public import LadderToQuadrillion_L1_22
public import LadderToQuadrillion_L1_23
public import LadderToQuadrillion_L1_24
public import LadderToQuadrillion_L2_8
public import LadderToQuadrillion_L2_9
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1419 : Covers 744475928297477 750964223763457 := merge a1418 a1417 (by decide +kernel)
theorem a1422 : Covers 736496390766597 741380826326017 := merge a1421 c2592 (by decide +kernel)
theorem a1427 : Covers 728508842115077 733401666282497 := merge a1426 c2672 (by decide +kernel)
theorem a1431 : Covers 720521503178757 725414537061377 := merge a1430 c2752 (by decide +kernel)
theorem a1437 : Covers 712543811141637 717435586733057 := merge a1436 c2832 (by decide +kernel)
theorem a1441 : Covers 704553997565957 709449422201857 := merge a1440 c2912 (by decide +kernel)
theorem a1446 : Covers 696572404826117 701465187050497 := merge a1445 c2992 (by decide +kernel)
theorem a1450 : Covers 688587288870917 693476925367297 := merge a1449 c3072 (by decide +kernel)
end LadderToQuadrillion
