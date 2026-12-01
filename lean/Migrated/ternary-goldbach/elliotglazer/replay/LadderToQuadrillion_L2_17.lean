module
public import LadderCheck
public import LadderToQuadrillion_L1_41
public import LadderToQuadrillion_L1_42
public import LadderToQuadrillion_L1_43
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1592 : Covers 466602868867077 469898879558657 := merge c5328 c5312 (by decide +kernel)
theorem a1593 : Covers 461812176781317 465108439131137 := merge c5376 c5360 (by decide +kernel)
theorem a1596 : Covers 458616830164997 461912505312257 := merge c5408 c5392 (by decide +kernel)
theorem a1597 : Covers 453827899686917 457126930277377 := merge c5456 c5440 (by decide +kernel)
theorem a1601 : Covers 450636663488517 453928228217857 := merge c5488 c5472 (by decide +kernel)
theorem a1602 : Covers 445843580649477 449136571442177 := merge c5536 c5520 (by decide +kernel)
theorem a1605 : Covers 442651128102917 445943909180417 := merge c5568 c5552 (by decide +kernel)
theorem a1606 : Covers 437865091694597 441154727044097 := merge c5616 c5600 (by decide +kernel)
end LadderToQuadrillion
