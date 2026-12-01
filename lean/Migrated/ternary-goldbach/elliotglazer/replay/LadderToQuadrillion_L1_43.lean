module
public import LadderCheck
public import LadderToQuadrillion_L0_43
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c5504 : Covers 449036242911237 450736992019457 := ranges rs5504 450636663488513 (prime_of_thm2B (R := 107440153) (k := 6776856) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5520 : Covers 447440310239237 449136571442177 := ranges rs5520 449036242911233 (prime_of_thm2B (R := 107058583) (k := 6395286) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5536 : Covers 445843580649477 447540638770177 := ranges rs5536 447440310239233 (prime_of_thm2B (R := 106678083) (k := 6014786) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5552 : Covers 444248277123077 445943909180417 := ranges rs5552 445843580649473 (prime_of_thm2B (R := 106297393) (k := 5634096) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5568 : Covers 442651128102917 444348605654017 := ranges rs5568 444248277123073 (prime_of_thm2B (R := 105917043) (k := 5253746) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5584 : Covers 441054398513157 442751456633857 := ranges rs5584 442651128102913 (prime_of_thm2B (R := 105536253) (k := 4872956) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5600 : Covers 439457459208197 441154727044097 := ranges rs5600 441054398513153 (prime_of_thm2B (R := 105155563) (k := 4492266) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5616 : Covers 437865091694597 439557787739137 := ranges rs5616 439457459208193 (prime_of_thm2B (R := 104774823) (k := 4111526) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
