module
public import LadderCheck
public import LadderToQuadrillion_L8_0
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1416 : Covers 750863895232517 1000100512654337 := merge a1415 a1338 (by decide +kernel)
theorem a1572 : Covers 500138090954757 750964223763457 := merge a1571 a1493 (by decide +kernel)
theorem a1729 : Covers 249365813788677 500238419485697 := merge a1728 a1650 (by decide +kernel)
theorem a1885 : Covers 51602522117 249466142319617 := merge a1884 a1806 (by decide +kernel)
end LadderToQuadrillion
