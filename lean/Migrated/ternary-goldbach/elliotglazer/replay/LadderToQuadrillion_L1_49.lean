module
public import LadderCheck
public import LadderToQuadrillion_L0_49
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c6272 : Covers 372378878083077 374073922937857 := ranges rs6272 373973594406913 (prime_of_thm2B (R := 89162253) (k := 5276172) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6288 : Covers 370779715796997 372479206614017 := ranges rs6288 372378878083073 (prime_of_thm2B (R := 88782043) (k := 4895962) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6304 : Covers 369181685972997 370880044327937 := ranges rs6304 370779715796993 (prime_of_thm2B (R := 88400773) (k := 4514692) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6320 : Covers 367584369180677 369282014503937 := ranges rs6320 369181685972993 (prime_of_thm2B (R := 88019773) (k := 4133692) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6336 : Covers 365986968502277 367684697711617 := ranges rs6336 367584369180673 (prime_of_thm2B (R := 87638943) (k := 3752862) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6352 : Covers 364387722330117 366087297033217 := ranges rs6352 365986968502273 (prime_of_thm2B (R := 87258093) (k := 3372012) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6368 : Covers 362786924265477 364488050861057 := ranges rs6368 364387722330113 (prime_of_thm2B (R := 86876803) (k := 2990722) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6384 : Covers 361188642783237 362887252796417 := ranges rs6384 362786924265473 (prime_of_thm2B (R := 86495143) (k := 2609062) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
