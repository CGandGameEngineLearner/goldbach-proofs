module
public import LadderCheck
public import LadderToQuadrillion_L0_65
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c8320 : Covers 167875226632197 169575346594817 := ranges rs8320 169475018063873 (prime_of_thm2B (R := 40405993) (k := 6851560) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8336 : Covers 166279671447557 167975555163137 := ranges rs8336 167875226632193 (prime_of_thm2B (R := 40024573) (k := 6470140) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8352 : Covers 164685039009797 166379999978497 := ranges rs8352 166279671447553 (prime_of_thm2B (R := 39644163) (k := 6089730) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8368 : Covers 163086044495877 164785367540737 := ranges rs8368 164685039009793 (prime_of_thm2B (R := 39263973) (k := 5709540) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8384 : Covers 161492376748037 163186373026817 := ranges rs8384 163086044495873 (prime_of_thm2B (R := 38882743) (k := 5328310) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8400 : Covers 159893088632837 161592705278977 := ranges rs8400 161492376748033 (prime_of_thm2B (R := 38502783) (k := 4948350) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8416 : Covers 158293926346757 159993417163777 := ranges rs8416 159893088632833 (prime_of_thm2B (R := 38121483) (k := 4567050) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8432 : Covers 156695686807557 158394254877697 := ranges rs8432 158293926346753 (prime_of_thm2B (R := 37740213) (k := 4185780) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
