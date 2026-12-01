module
public import LadderCheck
public import LadderToQuadrillion_L0_51
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c6528 : Covers 346807842373637 348505697412097 := ranges rs6528 348405368881153 (prime_of_thm2B (R := 83066313) (k := 7568840) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6544 : Covers 345213839081477 346908170904577 := ranges rs6544 346807842373633 (prime_of_thm2B (R := 82685433) (k := 7187960) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6560 : Covers 343614173478917 345314167612417 := ranges rs6560 345213839081473 (prime_of_thm2B (R := 82305393) (k := 6807920) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6576 : Covers 342015514509317 343714502009857 := ranges rs6576 343614173478913 (prime_of_thm2B (R := 81924003) (k := 6426530) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6592 : Covers 340419162406917 342115843040257 := ranges rs6592 342015514509313 (prime_of_thm2B (R := 81542853) (k := 6045380) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6608 : Covers 338820503437317 340519490937857 := ranges rs6608 340419162406913 (prime_of_thm2B (R := 81162253) (k := 5664780) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6624 : Covers 337220712005637 338920831968257 := ranges rs6624 338820503437313 (prime_of_thm2B (R := 80781103) (k := 5283630) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6640 : Covers 335620123656197 337321040536577 := ranges rs6640 337220712005633 (prime_of_thm2B (R := 80399683) (k := 4902210) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
