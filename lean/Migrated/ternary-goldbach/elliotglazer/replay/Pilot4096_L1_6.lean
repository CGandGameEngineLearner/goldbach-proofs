module
public import LadderCheck
public import Pilot4096_L0_6
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c768 : Covers 99999922091628429317 99999923788392948737 := ranges rs768 99999923688064417793 (prime_of_thm2B (R := 23841839715973) (k := 6493827) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c784 : Covers 99999920495234383877 99999922191956960257 := ranges rs784 99999922091628429313 (prime_of_thm2B (R := 23841839335353) (k := 6113207) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c800 : Covers 99999918909284155397 99999920595562914817 := ranges rs800 99999920495234383873 (prime_of_thm2B (R := 23841838954743) (k := 5732597) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c816 : Covers 99999917313267597317 99999919009612686337 := ranges rs816 99999918909284155393 (prime_of_thm2B (R := 23841838576623) (k := 5354476) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c832 : Covers 99999915717376868357 99999917413596128257 := ranges rs832 99999917313267597313 (prime_of_thm2B (R := 23841838196103) (k := 4973956) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c848 : Covers 99999914123876892677 99999915817705399297 := ranges rs848 99999915717376868353 (prime_of_thm2B (R := 23841837815613) (k := 4593466) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c864 : Covers 99999912531048005637 99999914224205423617 := ranges rs864 99999914123876892673 (prime_of_thm2B (R := 23841837435693) (k := 4213546) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c880 : Covers 99999910940022669317 99999912631376536577 := ranges rs880 99999912531048005633 (prime_of_thm2B (R := 23841837055933) (k := 3833786) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
