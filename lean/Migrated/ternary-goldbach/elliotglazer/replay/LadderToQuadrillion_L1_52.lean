module
public import LadderCheck
public import LadderToQuadrillion_L0_52
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c6656 : Covers 334022387433477 335720452187137 := ranges rs6656 335620123656193 (prime_of_thm2B (R := 80018073) (k := 4520600) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6672 : Covers 332424567324677 334122715964417 := ranges rs6672 334022387433473 (prime_of_thm2B (R := 79637143) (k := 4139670) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6688 : Covers 330826579443717 332524895855617 := ranges rs6688 332424567324673 (prime_of_thm2B (R := 79256193) (k := 3758720) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6704 : Covers 329230940372997 330926907974657 := ranges rs6704 330826579443713 (prime_of_thm2B (R := 78875203) (k := 3377730) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6720 : Covers 327634168840197 329331268903937 := ranges rs6720 329230940372993 (prime_of_thm2B (R := 78494773) (k := 2997300) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6736 : Covers 326037900623877 327734497371137 := ranges rs6736 327634168840193 (prime_of_thm2B (R := 78114073) (k := 2616600) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6752 : Covers 324442513211397 326138229154817 := ranges rs6752 326037900623873 (prime_of_thm2B (R := 77733493) (k := 2236020) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c6768 : Covers 322843854241797 324542841742337 := ranges rs6768 324442513211393 (prime_of_thm2B (R := 77353123) (k := 1855650) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
