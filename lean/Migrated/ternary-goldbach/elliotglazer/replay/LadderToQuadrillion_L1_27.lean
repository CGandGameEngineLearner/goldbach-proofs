module
public import LadderCheck
public import LadderToQuadrillion_L0_27
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3456 : Covers 653443089825797 655140189889537 := ranges rs3456 655039861358593 (prime_of_thm2B (R := 156173673) (k := 5178728) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3472 : Covers 651842082045957 653543418356737 := ranges rs3472 653443089825793 (prime_of_thm2B (R := 155792973) (k := 4798028) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3488 : Covers 650244891082757 651942410576897 := ranges rs3488 651842082045953 (prime_of_thm2B (R := 155411263) (k := 4416318) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3504 : Covers 648651894423557 650345219613697 := ranges rs3504 650244891082753 (prime_of_thm2B (R := 155030463) (k := 4035518) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3520 : Covers 647054116257797 648752222954497 := ranges rs3520 648651894423553 (prime_of_thm2B (R := 154650663) (k := 3655718) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3536 : Covers 645456505864197 647154444788737 := ranges rs3536 647054116257793 (prime_of_thm2B (R := 154269723) (k := 3274778) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3552 : Covers 643863844749317 645556834395137 := ranges rs3552 645456505864193 (prime_of_thm2B (R := 153888823) (k := 2893878) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3568 : Covers 642265353551877 643964173280257 := ranges rs3568 643863844749313 (prime_of_thm2B (R := 153509103) (k := 2514158) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
