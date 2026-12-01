module
public import LadderCheck
public import Pilot4096_L0_26
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3328 : Covers 99999667072660406277 99999668769718526977 := ranges rs3328 99999668669389996033 (prime_of_thm2B (R := 23841778914783) (k := 4412892) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3344 : Covers 99999665475846930437 99999667172988937217 := ranges rs3344 99999667072660406273 (prime_of_thm2B (R := 23841778534093) (k := 4032202) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3360 : Covers 99999663880123973637 99999665576175461377 := ranges rs3360 99999665475846930433 (prime_of_thm2B (R := 23841778153383) (k := 3651491) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3376 : Covers 99999662290860244997 99999663980452504577 := ranges rs3376 99999663880123973633 (prime_of_thm2B (R := 23841777772933) (k := 3271041) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3392 : Covers 99999660698870218757 99999662391188775937 := ranges rs3392 99999662290860244993 (prime_of_thm2B (R := 23841777394023) (k := 2892131) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3408 : Covers 99999659106922135557 99999660799198749697 := ranges rs3408 99999660698870218753 (prime_of_thm2B (R := 23841777014463) (k := 2512570) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3424 : Covers 99999657520929964037 99999659207250666497 := ranges rs3424 99999659106922135553 (prime_of_thm2B (R := 23841776634913) (k := 2133019) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3440 : Covers 99999655924074545157 99999657621258494977 := ranges rs3440 99999657520929964033 (prime_of_thm2B (R := 23841776256783) (k := 1754888) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
