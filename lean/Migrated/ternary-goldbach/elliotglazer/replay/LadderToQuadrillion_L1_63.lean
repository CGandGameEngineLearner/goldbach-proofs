module
public import LadderCheck
public import LadderToQuadrillion_L0_63
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c8064 : Covers 193445339594757 195145333728257 := ranges rs8064 195045005197313 (prime_of_thm2B (R := 46502353) (k := 4559312) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8080 : Covers 191849155264517 193545668125697 := ranges rs8080 193445339594753 (prime_of_thm2B (R := 46120963) (k := 4177922) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8096 : Covers 190248273313797 191949483795457 := ranges rs8096 191849155264513 (prime_of_thm2B (R := 45740403) (k := 3797362) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8112 : Covers 188649236856837 190348601844737 := ranges rs8112 190248273313793 (prime_of_thm2B (R := 45358723) (k := 3415682) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8128 : Covers 187051290918917 188749565387777 := ranges rs8128 188649236856833 (prime_of_thm2B (R := 44977483) (k := 3034442) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8144 : Covers 185453512753157 187151619449857 := ranges rs8144 187051290918913 (prime_of_thm2B (R := 44596503) (k := 2653462) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8160 : Covers 183856615391237 185553841284097 := ranges rs8160 185453512753153 (prime_of_thm2B (R := 44215563) (k := 2272522) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8176 : Covers 182256991731717 183956943922177 := ranges rs8176 183856615391233 (prime_of_thm2B (R := 43834833) (k := 1891792) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
