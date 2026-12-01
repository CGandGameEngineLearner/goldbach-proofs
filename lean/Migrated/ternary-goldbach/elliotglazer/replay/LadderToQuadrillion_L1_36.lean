module
public import LadderCheck
public import LadderToQuadrillion_L0_36
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c4608 : Covers 538469499666437 540168235508737 := ranges rs4608 540067906977793 (prime_of_thm2B (R := 128762223) (k := 2933102) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4624 : Covers 536872224817157 538569828197377 := ranges rs4624 538469499666433 (prime_of_thm2B (R := 128381133) (k := 2552012) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4640 : Covers 535276459917317 536972553348097 := ranges rs4640 536872224817153 (prime_of_thm2B (R := 128000313) (k := 2171192) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4656 : Covers 533679604498437 535376788448257 := ranges rs4656 535276459917313 (prime_of_thm2B (R := 127619853) (k := 1790732) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4672 : Covers 532079309750277 533779933029377 := ranges rs4672 533679604498433 (prime_of_thm2B (R := 127239133) (k := 1410012) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4688 : Covers 530482286559237 532179638281217 := ranges rs4688 532079309750273 (prime_of_thm2B (R := 126857593) (k := 1028472) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4704 : Covers 528883627589637 530582615090177 := ranges rs4704 530482286559233 (prime_of_thm2B (R := 126476833) (k := 647712) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4720 : Covers 527286101082117 528983956120577 := ranges rs4720 528883627589633 (prime_of_thm2B (R := 126095683) (k := 266562) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
