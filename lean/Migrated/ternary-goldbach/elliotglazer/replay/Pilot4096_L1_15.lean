module
public import LadderCheck
public import Pilot4096_L0_15
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1920 : Covers 99999807339623350277 99999809037352559617 := ranges rs1920 99999808937024028673 (prime_of_thm2B (R := 23841812357193) (k := 4300870) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1936 : Covers 99999805743648735237 99999807439951881217 := ranges rs1936 99999807339623350273 (prime_of_thm2B (R := 23841811976343) (k := 3920020) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1952 : Covers 99999804149645443077 99999805843977266177 := ranges rs1952 99999805743648735233 (prime_of_thm2B (R := 23841811595833) (k := 3539509) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1968 : Covers 99999802555642150917 99999804249973974017 := ranges rs1968 99999804149645443073 (prime_of_thm2B (R := 23841811215793) (k := 3159469) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1984 : Covers 99999800961471086597 99999802655970681857 := ranges rs1984 99999802555642150913 (prime_of_thm2B (R := 23841810835753) (k := 2779428) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2000 : Covers 99999799367635566597 99999801061799617537 := ranges rs2000 99999800961471086593 (prime_of_thm2B (R := 23841810455673) (k := 2399348) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2016 : Covers 99999797778036293637 99999799467964097537 := ranges rs2016 99999799367635566593 (prime_of_thm2B (R := 23841810075673) (k := 2019347) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2032 : Covers 99999796181893906437 99999797878364824577 := ranges rs2032 99999797778036293633 (prime_of_thm2B (R := 23841809696683) (k := 1640356) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
