module
public import LadderCheck
public import LadderToQuadrillion_L0_70
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c8960 : Covers 104004071718917 105702178415617 := ranges rs8960 105601849884673 (prime_of_thm2B (R := 25177443) (k := 11618) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8976 : Covers 102405454692357 104104400249857 := ranges rs8976 104004071718913 (prime_of_thm2B (R := 24796503) (k := 8019286) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c8992 : Covers 100806502121477 102505783223297 := ranges rs8992 102405454692353 (prime_of_thm2B (R := 24415363) (k := 7638146) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9008 : Covers 99205200740357 100906830652417 := ranges rs9008 100806502121473 (prime_of_thm2B (R := 24034143) (k := 7256926) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9024 : Covers 97608806694917 99305529271297 := ranges rs9024 99205200740353 (prime_of_thm2B (R := 23652363) (k := 6875146) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9040 : Covers 96010944643077 97709135225857 := ranges rs9040 97608806694913 (prime_of_thm2B (R := 23271753) (k := 6494536) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9056 : Covers 94413921452037 96111273174017 := ranges rs9056 96010944643073 (prime_of_thm2B (R := 22890793) (k := 6113576) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c9072 : Covers 92817024090117 94514249982977 := ranges rs9072 94413921452033 (prime_of_thm2B (R := 22510033) (k := 5732816) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end LadderToQuadrillion
