module
public import LadderCheck
public import LadderToQuadrillion_L0_19
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2432 : Covers 755656097267717 757353197331457 := ranges rs2432 757252868800513 (prime_of_thm2B (R := 180543153) (k := 4382384) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2448 : Covers 754059451564037 755756425798657 := ranges rs2448 755656097267713 (prime_of_thm2B (R := 180162453) (k := 4001684) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2464 : Covers 752462596145157 754159780094977 := ranges rs2464 754059451564033 (prime_of_thm2B (R := 179781783) (k := 3621014) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2480 : Covers 750863895232517 752562924676097 := ranges rs2480 752462596145153 (prime_of_thm2B (R := 179401063) (k := 3240294) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2496 : Covers 749267627016197 750964223763457 := ranges rs2496 750863895232513 (prime_of_thm2B (R := 179019903) (k := 2859134) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2512 : Covers 747670855483397 749367955547137 := ranges rs2512 749267627016193 (prime_of_thm2B (R := 178639323) (k := 2478554) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2528 : Covers 746074209779717 747771184014337 := ranges rs2528 747670855483393 (prime_of_thm2B (R := 178258623) (k := 2097854) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2544 : Covers 744475928297477 746174538310657 := ranges rs2544 746074209779713 (prime_of_thm2B (R := 177877953) (k := 1717184) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
