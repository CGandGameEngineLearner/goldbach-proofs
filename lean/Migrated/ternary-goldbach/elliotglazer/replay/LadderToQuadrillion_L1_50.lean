module
public import LadderCheck
public import LadderToQuadrillion_L0_50
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c6400 : Covers 359592835940357 361288971314177 := ranges rs6400 361188642783233 (prime_of_thm2B (R := 86114083) (k := 2228002) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6416 : Covers 357992667021317 359693164471297 := ranges rs6416 359592835940353 (prime_of_thm2B (R := 85733613) (k := 1847532) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6432 : Covers 356395140513797 358092995552257 := ranges rs6432 357992667021313 (prime_of_thm2B (R := 85352103) (k := 1466022) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6448 : Covers 354798536753157 356495469044737 := ranges rs6448 356395140513793 (prime_of_thm2B (R := 84971223) (k := 1085142) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6464 : Covers 353198367834117 354898865284097 := ranges rs6464 354798536753153 (prime_of_thm2B (R := 84590563) (k := 704482) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6480 : Covers 351600086351877 353298696365057 := ranges rs6480 353198367834113 (prime_of_thm2B (R := 84209053) (k := 322972) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6496 : Covers 350000672407557 351700414882817 := ranges rs6496 351600086351873 (prime_of_thm2B (R := 83827993) (k := 8330520) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6512 : Covers 348405368881157 350101000938497 := ranges rs6512 350000672407553 (prime_of_thm2B (R := 83446663) (k := 7949190) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
