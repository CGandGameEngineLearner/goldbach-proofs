module
public import LadderCheck
public import LadderToQuadrillion_L0_22
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c2816 : Covers 717335258202117 719029338366977 := ranges rs2816 718929009836033 (prime_of_thm2B (R := 171406033) (k := 3633872) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2832 : Covers 715738612498437 717435586733057 := ranges rs2832 717335258202113 (prime_of_thm2B (R := 171026053) (k := 3253892) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2848 : Covers 714143308972037 715838941029377 := ranges rs2848 715738612498433 (prime_of_thm2B (R := 170645383) (k := 2873222) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2864 : Covers 712543811141637 714243637502977 := ranges rs2864 714143308972033 (prime_of_thm2B (R := 170265033) (k := 2492872) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2880 : Covers 710947249324037 712644139672577 := ranges rs2880 712543811141633 (prime_of_thm2B (R := 169883683) (k := 2111522) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2896 : Covers 709349093670917 711047577854977 := ranges rs2896 710947249324033 (prime_of_thm2B (R := 169503033) (k := 1730872) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2912 : Covers 707749721669637 709449422201857 := ranges rs2912 709349093670913 (prime_of_thm2B (R := 169122003) (k := 1349842) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c2928 : Covers 706152279048197 707850050200577 := ranges rs2928 707749721669633 (prime_of_thm2B (R := 168740683) (k := 968522) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
