module
public import LadderCheck
public import Pilot4096_L0_7
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem c896 : Covers 99999909345767718917 99999911040351200257 := ranges rs896 99999910940022669313 (prime_of_thm2B (R := 23841836676603) (k := 3454455) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c912 : Covers 99999907753190490117 99999909446096249857 := ranges rs912 99999909345767718913 (prime_of_thm2B (R := 23841836296503) (k := 3074355) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c928 : Covers 99999906157886963717 99999907853519021057 := ranges rs928 99999907753190490113 (prime_of_thm2B (R := 23841835916803) (k := 2694654) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c944 : Covers 99999904561283203077 99999906258215494657 := ranges rs944 99999906157886963713 (prime_of_thm2B (R := 23841835536453) (k := 2314304) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c960 : Covers 99999902968034885637 99999904661611734017 := ranges rs960 99999904561283203073 (prime_of_thm2B (R := 23841835155793) (k := 1933643) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c976 : Covers 99999901373989650437 99999903068363416577 := ranges rs976 99999902968034885633 (prime_of_thm2B (R := 23841834775933) (k := 1553781) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c992 : Covers 99999899778266693637 99999901474318181377 := ranges rs992 99999901373989650433 (prime_of_thm2B (R := 23841834395883) (k := 1173729) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
theorem c1008 : Covers 99999898190135427077 99999899878595224577 := ranges rs1008 99999899778266693633 (prime_of_thm2B (R := 23841834015433) (k := 793274) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end Pilot4096
