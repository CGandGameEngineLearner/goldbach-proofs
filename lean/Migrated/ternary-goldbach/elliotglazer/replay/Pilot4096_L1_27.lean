module
public import LadderCheck
public import Pilot4096_L0_27
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3456 : Covers 99999654333720297477 99999656024403076097 := ranges rs3456 99999655924074545153 (prime_of_thm2B (R := 23841775876063) (k := 1374166) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3472 : Covers 99999652742107758597 99999654434048828417 := ranges rs3472 99999654333720297473 (prime_of_thm2B (R := 23841775496893) (k := 994993) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3488 : Covers 99999651147181719557 99999652842436289537 := ranges rs3488 99999652742107758593 (prime_of_thm2B (R := 23841775117423) (k := 615516) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3504 : Covers 99999649558505193477 99999651247510250497 := ranges rs3504 99999651147181719553 (prime_of_thm2B (R := 23841774737163) (k := 235226) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3520 : Covers 99999647958713761797 99999649658833724417 := ranges rs3520 99999649558505193473 (prime_of_thm2B (R := 23841774358393) (k := 8245111) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3536 : Covers 99999646359048159237 99999648059042292737 := ranges rs3536 99999647958713761793 (prime_of_thm2B (R := 23841773976973) (k := 7863691) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3552 : Covers 99999644766638702597 99999646459376690177 := ranges rs3552 99999646359048159233 (prime_of_thm2B (R := 23841773595583) (k := 7482301) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3568 : Covers 99999643173012897797 99999644866967233537 := ranges rs3568 99999644766638702593 (prime_of_thm2B (R := 23841773215923) (k := 7102641) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
