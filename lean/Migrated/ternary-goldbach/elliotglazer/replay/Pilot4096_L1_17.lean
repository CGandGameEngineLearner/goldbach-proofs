module
public import LadderCheck
public import Pilot4096_L0_17
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2176 : Covers 99999781845259517957 99999783539842999297 := ranges rs2176 99999783439514468353 (prime_of_thm2B (R := 23841806278113) (k := 6610399) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2192 : Covers 99999780248907415557 99999781945588048897 := ranges rs2192 99999781845259517953 (prime_of_thm2B (R := 23841805898013) (k := 6230299) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2208 : Covers 99999778656749617157 99999780349235946497 := ranges rs2208 99999780248907415553 (prime_of_thm2B (R := 23841805517413) (k := 5849699) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2224 : Covers 99999777064382103557 99999778757078148097 := ranges rs2224 99999778656749617153 (prime_of_thm2B (R := 23841805137813) (k := 5470098) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2240 : Covers 99999775473650368517 99999777164710634497 := ranges rs2240 99999777064382103553 (prime_of_thm2B (R := 23841804758163) (k := 5090448) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2256 : Covers 99999773880947310597 99999775573978899457 := ranges rs2256 99999775473650368513 (prime_of_thm2B (R := 23841804378903) (k := 4711188) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2272 : Covers 99999772284259663877 99999773981275841537 := ranges rs2272 99999773880947310593 (prime_of_thm2B (R := 23841803999173) (k := 4331458) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2288 : Covers 99999770686733156357 99999772384588194817 := ranges rs2288 99999772284259663873 (prime_of_thm2B (R := 23841803618493) (k := 3950778) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
