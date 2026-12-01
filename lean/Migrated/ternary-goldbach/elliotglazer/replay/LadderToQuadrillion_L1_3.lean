module
public import LadderCheck
public import LadderToQuadrillion_L0_3
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c384 : Covers 960090962132997 961787684709377 := ranges rs384 961687356178433 (prime_of_thm2B (R := 229284133) (k := 2791716) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c400 : Covers 958489786580997 960191290663937 := ranges rs400 960090962132993 (prime_of_thm2B (R := 228903523) (k := 2411106) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c416 : Covers 956890834010117 958590115111937 := ranges rs416 958489786580993 (prime_of_thm2B (R := 228521773) (k := 2029356) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c432 : Covers 955293097787397 956991162541057 := ranges rs432 956890834010113 (prime_of_thm2B (R := 228140553) (k := 1648136) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c448 : Covers 953695277678597 955393426318337 := ranges rs448 955293097787393 (prime_of_thm2B (R := 227759623) (k := 1267206) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c464 : Covers 952096241221637 953795606209537 := ranges rs464 953695277678593 (prime_of_thm2B (R := 227378673) (k := 886256) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c480 : Covers 950496198131717 952196569752577 := ranges rs480 952096241221633 (prime_of_thm2B (R := 226997433) (k := 505016) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c496 : Covers 948900307402757 950596526662657 := ranges rs496 950496198131713 (prime_of_thm2B (R := 226615953) (k := 123536) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
