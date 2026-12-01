module
public import LadderCheck
public import LadderToQuadrillion_L0_23
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2944 : Covers 704553997565957 706252607579137 := ranges rs2944 706152279048193 (prime_of_thm2B (R := 168359823) (k := 587662) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2960 : Covers 702957897121797 704654326096897 := ranges rs2960 704553997565953 (prime_of_thm2B (R := 167978763) (k := 206602) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2976 : Covers 701364858519557 703058225652737 := ranges rs2976 702957897121793 (prime_of_thm2B (R := 167598223) (k := 8214670) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2992 : Covers 699765318746117 701465187050497 := ranges rs2992 701364858519553 (prime_of_thm2B (R := 167218413) (k := 7834860) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3008 : Covers 698169805504517 699865647277057 := ranges rs3008 699765318746113 (prime_of_thm2B (R := 166837053) (k := 7453500) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3024 : Covers 696572404826117 698270134035457 := ranges rs3024 698169805504513 (prime_of_thm2B (R := 166456653) (k := 7073100) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3040 : Covers 694971480932357 696672733357057 := ranges rs3040 696572404826113 (prime_of_thm2B (R := 166075803) (k := 6692250) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3056 : Covers 693376596836357 695071809463297 := ranges rs3056 694971480932353 (prime_of_thm2B (R := 165694113) (k := 6310560) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
