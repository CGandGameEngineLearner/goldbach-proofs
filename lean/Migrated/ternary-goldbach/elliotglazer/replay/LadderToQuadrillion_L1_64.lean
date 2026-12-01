module
public import LadderCheck
public import LadderToQuadrillion_L0_64
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c8192 : Covers 180662359293957 182357320262657 := ranges rs8192 182256991731713 (prime_of_thm2B (R := 43453453) (k := 1510412) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8208 : Covers 179064958615557 180762687824897 := ranges rs8208 180662359293953 (prime_of_thm2B (R := 43073263) (k := 1130222) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8224 : Covers 177465628557317 179165287146497 := ranges rs8224 179064958615553 (prime_of_thm2B (R := 42692413) (k := 749372) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8240 : Covers 175866717929477 177565957088257 := ranges rs8240 177465628557313 (prime_of_thm2B (R := 42311103) (k := 368062) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8256 : Covers 174268604219397 175967046460417 := ranges rs8256 175866717929473 (prime_of_thm2B (R := 41929893) (k := 8375460) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8272 : Covers 172670280794117 174368932750337 := ranges rs8272 174268604219393 (prime_of_thm2B (R := 41548873) (k := 7994440) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8288 : Covers 171073005944837 172770609325057 := ranges rs8288 172670280794113 (prime_of_thm2B (R := 41167803) (k := 7613370) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8304 : Covers 169475018063877 171173334475777 := ranges rs8304 171073005944833 (prime_of_thm2B (R := 40786983) (k := 7232550) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
