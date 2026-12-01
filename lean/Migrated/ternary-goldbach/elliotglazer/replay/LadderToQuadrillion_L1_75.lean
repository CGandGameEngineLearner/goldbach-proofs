module
public import LadderCheck
public import LadderToQuadrillion_L0_75
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c9600 : Covers 40102801702917 41796504380417 := ranges rs9600 41696175849473 (prime_of_thm2B (R := 9941143) (k := 1552534) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9616 : Covers 38502716669957 40203130233857 := ranges rs9616 40102801702913 (prime_of_thm2B (R := 9561253) (k := 1172644) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9632 : Covers 36907958403077 38603045200897 := ranges rs9632 38502716669953 (prime_of_thm2B (R := 9179763) (k := 791154) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9648 : Covers 35311228813317 37008286934017 := ranges rs9648 36907958403073 (prime_of_thm2B (R := 8799543) (k := 410934) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9664 : Covers 33712653729797 35411557344257 := ranges rs9664 35311228813313 (prime_of_thm2B (R := 8418853) (k := 30244) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9680 : Covers 32117266317317 33812982260737 := ranges rs9680 33712653729793 (prime_of_thm2B (R := 8037723) (k := 8037723) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9696 : Covers 30519907581957 32217594848257 := ranges rs9696 32117266317313 (prime_of_thm2B (R := 7657353) (k := 7657353) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9712 : Covers 28920871124997 30620236112897 := ranges rs9712 30519907581953 (prime_of_thm2B (R := 7276513) (k := 7276513) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
