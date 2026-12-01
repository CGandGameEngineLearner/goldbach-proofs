module
public import LadderCheck
public import LadderToQuadrillion_L0_10
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c1280 : Covers 870646464643077 872341677270017 := ranges rs1280 872241348739073 (prime_of_thm2B (R := 207958543) (k := 6631950) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1296 : Covers 869049567281157 870746793174017 := ranges rs1296 870646464643073 (prime_of_thm2B (R := 207578293) (k := 6251700) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1312 : Covers 867450363052037 869149895812097 := ranges rs1312 869049567281153 (prime_of_thm2B (R := 207197563) (k := 5870970) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1328 : Covers 865852710715397 867550691582977 := ranges rs1328 867450363052033 (prime_of_thm2B (R := 206816283) (k := 5489690) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1344 : Covers 864256945815557 865953039246337 := ranges rs1344 865852710715393 (prime_of_thm2B (R := 206435373) (k := 5108780) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1360 : Covers 862665962422277 864357274346497 := ranges rs1360 864256945815553 (prime_of_thm2B (R := 206054913) (k := 4728320) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1376 : Covers 861068184256517 862766290953217 := ranges rs1376 862665962422273 (prime_of_thm2B (R := 205675593) (k := 4349000) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1392 : Covers 859472419356677 861168512787457 := ranges rs1392 861068184256513 (prime_of_thm2B (R := 205294653) (k := 3968060) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
