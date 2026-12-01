module
public import LadderCheck
public import LadderToQuadrillion_L0_44
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c5632 : Covers 436267858788357 437965420225537 := ranges rs5632 437865091694593 (prime_of_thm2B (R := 104395173) (k := 3731876) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5648 : Covers 434673226350597 436368187319297 := ranges rs5648 436267858788353 (prime_of_thm2B (R := 104014363) (k := 3351066) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5664 : Covers 433075951501317 434773554881537 := ranges rs5664 434673226350593 (prime_of_thm2B (R := 103634173) (k := 2970876) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5680 : Covers 431480941576197 433176280032257 := ranges rs5680 433075951501313 (prime_of_thm2B (R := 103253353) (k := 2590056) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5696 : Covers 429883876442117 431581270107137 := ranges rs5696 431480941576193 (prime_of_thm2B (R := 102873073) (k := 2209776) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5712 : Covers 428286979080197 429984204973057 := ranges rs5712 429883876442113 (prime_of_thm2B (R := 102492303) (k := 1829006) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5728 : Covers 426689830060037 428387307611137 := ranges rs5728 428286979080193 (prime_of_thm2B (R := 102111573) (k := 1448276) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c5744 : Covers 425094484590597 426790158590977 := ranges rs5744 426689830060033 (prime_of_thm2B (R := 101730783) (k := 1067486) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
