module
public import LadderCheck
public import LadderToQuadrillion_L9_0
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1573 : Covers 500138090954757 1000100512654337 := merge a1572 a1416 (by decide +kernel)
theorem a1886 : Covers 51602522117 500238419485697 := merge a1885 a1729 (by decide +kernel)
end LadderToQuadrillion
