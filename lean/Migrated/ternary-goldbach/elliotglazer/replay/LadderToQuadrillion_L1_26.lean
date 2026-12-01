module
public import LadderCheck
public import LadderToQuadrillion_L0_26
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c3328 : Covers 666225105436677 667922792702977 := ranges rs3328 667822464172033 (prime_of_thm2B (R := 159221283) (k := 8226338) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3344 : Covers 664626907840517 666325433967617 := ranges rs3344 666225105436673 (prime_of_thm2B (R := 158840443) (k := 7845498) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3360 : Covers 663030136307717 664727236371457 := ranges rs3360 664626907840513 (prime_of_thm2B (R := 158459403) (k := 7464458) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3376 : Covers 661432400084997 663130464838657 := ranges rs3376 663030136307713 (prime_of_thm2B (R := 158078703) (k := 7083758) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3392 : Covers 659833447514117 661532728615937 := ranges rs3392 661432400084993 (prime_of_thm2B (R := 157697773) (k := 6702828) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3408 : Covers 658236927639557 659933776045057 := ranges rs3408 659833447514113 (prime_of_thm2B (R := 157316553) (k := 6321608) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3424 : Covers 656636507062277 658337256170497 := ranges rs3424 658236927639553 (prime_of_thm2B (R := 156935913) (k := 5940968) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c3440 : Covers 655039861358597 656736835593217 := ranges rs3440 656636507062273 (prime_of_thm2B (R := 156554343) (k := 5559398) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
