module
public import LadderCheck
public import LadderToQuadrillion_L0_41
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c5248 : Covers 474587187904517 476285336544257 := ranges rs5248 476185008013313 (prime_of_thm2B (R := 113531353) (k := 4479448) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5264 : Covers 472991800492037 474687516435457 := ranges rs5264 474587187904513 (prime_of_thm2B (R := 113150403) (k := 4098498) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5280 : Covers 471394945073157 473092129022977 := ranges rs5280 472991800492033 (prime_of_thm2B (R := 112770033) (k := 3718128) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5296 : Covers 469798551027717 471495273604097 := ranges rs5296 471394945073153 (prime_of_thm2B (R := 112389313) (k := 3337408) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5312 : Covers 468199388741637 469898879558657 := ranges rs5312 469798551027713 (prime_of_thm2B (R := 112008703) (k := 2956798) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5328 : Covers 466602868867077 468299717272577 := ranges rs5328 468199388741633 (prime_of_thm2B (R := 111627433) (k := 2575528) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5344 : Covers 465008110600197 466703197398017 := ranges rs5344 466602868867073 (prime_of_thm2B (R := 111246793) (k := 2194888) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5360 : Covers 463411842383877 465108439131137 := ranges rs5360 465008110600193 (prime_of_thm2B (R := 110866573) (k := 1814668) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
