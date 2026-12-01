module
public import LadderCheck
public import LadderToQuadrillion_L0_74
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c9472 : Covers 52875296243717 54570676642817 := ranges rs9472 54470348111873 (prime_of_thm2B (R := 12986743) (k := 4598134) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9488 : Covers 51282299584517 52975624774657 := ranges rs9488 52875296243713 (prime_of_thm2B (R := 12606453) (k := 4217844) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9504 : Covers 49685821652997 51382628115457 := ranges rs9504 51282299584513 (prime_of_thm2B (R := 12226653) (k := 3838044) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9520 : Covers 48086239936517 49786150183937 := ranges rs9520 49685821652993 (prime_of_thm2B (R := 11846023) (k := 3457414) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9536 : Covers 46489384517637 48186568467457 := ranges rs9536 48086239936513 (prime_of_thm2B (R := 11464653) (k := 3076044) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9552 : Covers 44893200187397 46589713048577 := ranges rs9552 46489384517633 (prime_of_thm2B (R := 11083933) (k := 2695324) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9568 : Covers 43296973914117 44993528718337 := ranges rs9568 44893200187393 (prime_of_thm2B (R := 10703373) (k := 2314764) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9584 : Covers 41696175849477 43397302445057 := ranges rs9584 43296973914113 (prime_of_thm2B (R := 10322803) (k := 1934194) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
