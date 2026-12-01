module
public import LadderCheck
public import LadderToQuadrillion_L0_30
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3840 : Covers 615115162386437 616811759133697 := ranges rs3840 616711430602753 (prime_of_thm2B (R := 147035463) (k := 4429126) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3856 : Covers 613516503416837 615215490917377 := ranges rs3856 615115162386433 (prime_of_thm2B (R := 146654883) (k := 4048546) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3872 : Covers 611918347763717 613616831947777 := ranges rs3872 613516503416833 (prime_of_thm2B (R := 146273733) (k := 3667396) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3888 : Covers 610322750636037 612018676294657 := ranges rs3888 611918347763713 (prime_of_thm2B (R := 145892703) (k := 3286366) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3904 : Covers 608724804698117 610423079166977 := ranges rs3904 610322750636033 (prime_of_thm2B (R := 145512283) (k := 2905946) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3920 : Covers 607128326766597 608825133229057 := ranges rs3920 608724804698113 (prime_of_thm2B (R := 145131303) (k := 2524966) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3936 : Covers 605530674429957 607228655297537 := ranges rs3936 607128326766593 (prime_of_thm2B (R := 144750673) (k := 2144336) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3952 : Covers 603931218542597 605631002960897 := ranges rs3952 605530674429953 (prime_of_thm2B (R := 144369763) (k := 1763426) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
