module
public import LadderCheck
public import Pilot4096_L0_5
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c640 : Covers 99999934849946222597 99999936544319988737 := ranges rs640 99999936443991457793 (prime_of_thm2B (R := 23841842757223) (k := 1146461) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c656 : Covers 99999933255942930437 99999934950274753537 := ranges rs656 99999934849946222593 (prime_of_thm2B (R := 23841842377173) (k := 766406) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c672 : Covers 99999931659423055877 99999933356271461377 := ranges rs672 99999933255942930433 (prime_of_thm2B (R := 23841841997133) (k := 386351) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c688 : Covers 99999930065168105477 99999931759751586817 := ranges rs688 99999931659423055873 (prime_of_thm2B (R := 23841841616493) (k := 3197) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c704 : Covers 99999928471290642437 99999930165496636417 := ranges rs704 99999930065168105473 (prime_of_thm2B (R := 23841841236393) (k := 8014247) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c720 : Covers 99999926876658204677 99999928571619173377 := ranges rs720 99999928471290642433 (prime_of_thm2B (R := 23841840856383) (k := 7634237) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c736 : Covers 99999925281648279557 99999926976986735617 := ranges rs736 99999926876658204673 (prime_of_thm2B (R := 23841840476193) (k := 7254047) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c752 : Covers 99999923688064417797 99999925381976810497 := ranges rs752 99999925281648279553 (prime_of_thm2B (R := 23841840095913) (k := 6873767) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
