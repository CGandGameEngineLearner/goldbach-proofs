module
public import LadderCheck
public import LadderToQuadrillion_L0_72
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c9216 : Covers 78444905889797 80140789605377 := ranges rs9216 80040461074433 (prime_of_thm2B (R := 19083133) (k := 2305916) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9232 : Covers 76845659717637 78545234420737 := ranges rs9232 78444905889793 (prime_of_thm2B (R := 18702723) (k := 1925506) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9248 : Covers 75250356191237 76945988248577 := ranges rs9248 76845659717633 (prime_of_thm2B (R := 18321433) (k := 1544216) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9264 : Covers 73648928980997 75350684722177 := ranges rs9264 75250356191233 (prime_of_thm2B (R := 17941083) (k := 1163866) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9280 : Covers 72053541568517 73749257511937 := ranges rs9280 73648928980993 (prime_of_thm2B (R := 17559273) (k := 782056) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9296 : Covers 70453624307717 72153870099457 := ranges rs9296 72053541568513 (prime_of_thm2B (R := 17178903) (k := 401686) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9312 : Covers 68852994015237 70553952838657 := ranges rs9312 70453624307713 (prime_of_thm2B (R := 16797453) (k := 20236) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9328 : Covers 67254460874757 68953322546177 := ranges rs9328 68852994015233 (prime_of_thm2B (R := 16415833) (k := 8027224) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
