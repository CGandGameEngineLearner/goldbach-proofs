module
public import LadderCheck
public import LadderToQuadrillion_L0_0
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c0 : Covers 998400476577797 1000100512654337 := ranges rs0 1000000184123393 (prime_of_thm2B (R := 238418623) (k := 3537598) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c16 : Covers 996802992013317 998500805108737 := ranges rs16 998400476577793 (prime_of_thm2B (R := 238037223) (k := 3156198) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c32 : Covers 995207730429957 996903320544257 := ranges rs32 996802992013313 (prime_of_thm2B (R := 237656353) (k := 2775328) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c48 : Covers 993609784492037 995308058960897 := ranges rs48 995207730429953 (prime_of_thm2B (R := 237276013) (k := 2394988) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c64 : Covers 992010244718597 993710113022977 := ranges rs64 993609784492033 (prime_of_thm2B (R := 236895033) (k := 2014008) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c80 : Covers 990410075799557 992110573249537 := ranges rs80 992010244718593 (prime_of_thm2B (R := 236513673) (k := 1632648) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c96 : Covers 988812045975557 990510404330497 := ranges rs96 990410075799553 (prime_of_thm2B (R := 236132163) (k := 1251138) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c112 : Covers 987214435581957 988912374506497 := ranges rs112 988812045975553 (prime_of_thm2B (R := 235751163) (k := 870138) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
