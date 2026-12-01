module
public import LadderCheck
public import LadderToQuadrillion_L0_37
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c4736 : Covers 525686771023877 527386429613057 := ranges rs4736 527286101082113 (prime_of_thm2B (R := 125714803) (k := 8274290) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4752 : Covers 524086266560517 525787099554817 := ranges rs4752 525686771023873 (prime_of_thm2B (R := 125333493) (k := 7892980) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4768 : Covers 522491256635397 524186595091457 := ranges rs4768 524086266560513 (prime_of_thm2B (R := 124951903) (k := 7511390) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4784 : Covers 520894443159557 522591585166337 := ranges rs4784 522491256635393 (prime_of_thm2B (R := 124571623) (k := 7131110) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4800 : Covers 519296077791237 520994771690497 := ranges rs4800 520894443159553 (prime_of_thm2B (R := 124190913) (k := 6750400) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4816 : Covers 517698257682437 519396406322177 := ranges rs4816 519296077791233 (prime_of_thm2B (R := 123809833) (k := 6369320) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4832 : Covers 516099766484997 517798586213377 := ranges rs4832 517698257682433 (prime_of_thm2B (R := 123428883) (k := 5988370) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4848 : Covers 514506643996677 516200095015937 := ranges rs4848 516099766484993 (prime_of_thm2B (R := 123047773) (k := 5607260) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
