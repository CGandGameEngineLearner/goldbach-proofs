module
public import LadderCheck
public import LadderToQuadrillion_L0_57
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c7296 : Covers 270128709107717 271827361063937 := ranges rs7296 271727032532993 (prime_of_thm2B (R := 64784773) (k := 6064516) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7312 : Covers 268528204644357 270229037638657 := ranges rs7312 270128709107713 (prime_of_thm2B (R := 64403703) (k := 5683446) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7328 : Covers 266929126244357 268628533175297 := ranges rs7328 268528204644353 (prime_of_thm2B (R := 64022113) (k := 5301856) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7344 : Covers 265331348078597 267029454775297 := ranges rs7344 266929126244353 (prime_of_thm2B (R := 63640863) (k := 4920606) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7360 : Covers 263733066596357 265431676609537 := ranges rs7360 265331348078593 (prime_of_thm2B (R := 63259923) (k := 4539666) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7376 : Covers 262140363538437 263833395127297 := ranges rs7376 263733066596353 (prime_of_thm2B (R := 62878863) (k := 4158606) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7392 : Covers 260546066644997 262240692069377 := ranges rs7392 262140363538433 (prime_of_thm2B (R := 62499133) (k := 3778876) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c7408 : Covers 258950301745157 260646395175937 := ranges rs7408 260546066644993 (prime_of_thm2B (R := 62119023) (k := 3398766) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
