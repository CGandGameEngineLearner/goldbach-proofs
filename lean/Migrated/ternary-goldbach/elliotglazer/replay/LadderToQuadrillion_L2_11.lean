module
public import LadderCheck
public import LadderToQuadrillion_L1_26
public import LadderToQuadrillion_L1_27
public import LadderToQuadrillion_L1_28
public import LadderToQuadrillion_L1_29
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1473 : Covers 655039861358597 658337256170497 := merge c3440 c3424 (by decide +kernel)
theorem a1474 : Covers 650244891082757 653543418356737 := merge c3488 c3472 (by decide +kernel)
theorem a1477 : Covers 647054116257797 650345219613697 := merge c3520 c3504 (by decide +kernel)
theorem a1478 : Covers 642265353551877 645556834395137 := merge c3568 c3552 (by decide +kernel)
theorem a1482 : Covers 639065099599877 642365682082817 := merge c3600 c3584 (by decide +kernel)
theorem a1483 : Covers 634272058703877 637568656598017 := merge c3648 c3632 (by decide +kernel)
theorem a1486 : Covers 631080612790277 634372387234817 := merge c3680 c3664 (by decide +kernel)
theorem a1487 : Covers 626289585160197 629584337560577 := merge c3728 c3712 (by decide +kernel)
end LadderToQuadrillion
