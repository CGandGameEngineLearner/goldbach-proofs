module
public import LadderCheck
public import LadderToQuadrillion_L0_31
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3968 : Covers 602333985636357 604031547073537 := ranges rs3968 603931218542593 (prime_of_thm2B (R := 143988423) (k := 1382086) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3984 : Covers 600735452495877 602434314167297 := ranges rs3984 602333985636353 (prime_of_thm2B (R := 143607613) (k := 1001276) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4000 : Covers 599139016507397 600835781026817 := ranges rs4000 600735452495873 (prime_of_thm2B (R := 143226493) (k := 620156) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4016 : Covers 597541406113797 599239345038337 := ranges rs4016 599139016507393 (prime_of_thm2B (R := 142845873) (k := 239536) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4032 : Covers 595942705201157 597641734644737 := ranges rs4032 597541406113793 (prime_of_thm2B (R := 142464973) (k := 8247244) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4048 : Covers 594345849782277 596043033732097 := ranges rs4048 595942705201153 (prime_of_thm2B (R := 142083813) (k := 7866084) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4064 : Covers 592752601464837 594446178313217 := ranges rs4064 594345849782273 (prime_of_thm2B (R := 141703093) (k := 7485364) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c4080 : Covers 591153774723077 592852929995777 := ranges rs4080 592752601464833 (prime_of_thm2B (R := 141323233) (k := 7105504) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
