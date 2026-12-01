module
public import LadderCheck
public import Pilot4096_L0_0
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c0 : Covers 99999998617669599237 100000000309694555137 := ranges rs0 100000000209366024193 (prime_of_thm2B (R := 23841857960073) (k := 7960711) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c16 : Covers 99999997020268920837 99999998717998130177 := ranges rs16 99999998617669599233 (prime_of_thm2B (R := 23841857580583) (k := 7581221) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c32 : Covers 99999995425762312197 99999997120597451777 := ranges rs32 99999997020268920833 (prime_of_thm2B (R := 23841857199733) (k := 7200371) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c48 : Covers 99999993833646456837 99999995526090843137 := ranges rs48 99999995425762312193 (prime_of_thm2B (R := 23841856819573) (k := 6820211) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c64 : Covers 99999992245515190277 99999993933974987777 := ranges rs64 99999993833646456833 (prime_of_thm2B (R := 23841856439983) (k := 6440621) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c80 : Covers 99999990654028480517 99999992345843721217 := ranges rs80 99999992245515190273 (prime_of_thm2B (R := 23841856061343) (k := 6061981) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c96 : Covers 99999989057676378117 99999990754357011457 := ranges rs96 99999990654028480513 (prime_of_thm2B (R := 23841855681903) (k := 5682540) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c112 : Covers 99999987464260288517 99999989158004909057 := ranges rs112 99999989057676378113 (prime_of_thm2B (R := 23841855301303) (k := 5301940) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
