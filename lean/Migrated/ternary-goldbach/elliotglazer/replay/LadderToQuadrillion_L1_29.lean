module
public import LadderCheck
public import LadderToQuadrillion_L0_29
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3712 : Covers 627887321382917 629584337560577 := ranges rs3712 629484009029633 (prime_of_thm2B (R := 150080683) (k := 7474346) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3728 : Covers 626289585160197 627987649913857 := ranges rs3728 627887321382913 (prime_of_thm2B (R := 149700003) (k := 7093666) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3744 : Covers 624691890880517 626389913691137 := ranges rs3744 626289585160193 (prime_of_thm2B (R := 149319073) (k := 6712736) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3760 : Covers 623094028828677 624792219411457 := ranges rs3760 624691890880513 (prime_of_thm2B (R := 148938153) (k := 6331816) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3776 : Covers 621495873175557 623194357359617 := ranges rs3776 623094028828673 (prime_of_thm2B (R := 148557193) (k := 5950856) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3792 : Covers 619901366566917 621596201706497 := ranges rs3792 621495873175553 (prime_of_thm2B (R := 148176163) (k := 5569826) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3808 : Covers 618307069673477 620001695097857 := ranges rs3808 619901366566913 (prime_of_thm2B (R := 147796003) (k := 5189666) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3824 : Covers 616711430602757 618407398204417 := ranges rs3824 618307069673473 (prime_of_thm2B (R := 147415893) (k := 4809556) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
