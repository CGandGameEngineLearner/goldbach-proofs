module
public import LadderCheck
public import LadderToQuadrillion_L10_0
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1887 : Covers 51602522117 1000100512654337 := merge a1886 a1573 (by decide +kernel)
end LadderToQuadrillion
