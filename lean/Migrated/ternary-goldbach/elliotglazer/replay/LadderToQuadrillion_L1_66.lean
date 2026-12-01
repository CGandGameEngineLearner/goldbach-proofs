module
public import LadderCheck
public import LadderToQuadrillion_L0_66
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c8448 : Covers 155097615040517 156796015338497 := ranges rs8448 156695686807553 (prime_of_thm2B (R := 37359163) (k := 3804730) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8464 : Covers 153506925248517 155197943571457 := ranges rs8464 155097615040513 (prime_of_thm2B (R := 36978153) (k := 3423720) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8480 : Covers 151913551101957 153607253779457 := ranges rs8480 153506925248513 (prime_of_thm2B (R := 36598903) (k := 3044470) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8496 : Covers 150316611796997 152013879632897 := ranges rs8496 151913551101953 (prime_of_thm2B (R := 36219013) (k := 2664580) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8512 : Covers 148720972726277 150416940327937 := ranges rs8512 150316611796993 (prime_of_thm2B (R := 35838273) (k := 2283840) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8528 : Covers 147127514693637 148821301257217 := ranges rs8528 148720972726273 (prime_of_thm2B (R := 35457843) (k := 1903410) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8544 : Covers 145527932977157 147227843224577 := ranges rs8544 147127514693633 (prime_of_thm2B (R := 35077933) (k := 1523500) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8560 : Covers 143932587507717 145628261508097 := ranges rs8560 145527932977153 (prime_of_thm2B (R := 34696563) (k := 1142130) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
