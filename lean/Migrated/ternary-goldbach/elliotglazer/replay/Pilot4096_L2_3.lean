module
public import LadderCheck
public import Pilot4096_L1_6
public import Pilot4096_L1_7
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a566 : Covers 99999920495234383877 99999923788392948737 := merge c784 c768 (by decide +kernel)
theorem a567 : Covers 99999917313267597317 99999920595562914817 := merge c816 c800 (by decide +kernel)
theorem a569 : Covers 99999914123876892677 99999917413596128257 := merge c848 c832 (by decide +kernel)
theorem a570 : Covers 99999910940022669317 99999914224205423617 := merge c880 c864 (by decide +kernel)
theorem a573 : Covers 99999907753190490117 99999911040351200257 := merge c912 c896 (by decide +kernel)
theorem a574 : Covers 99999904561283203077 99999907853519021057 := merge c944 c928 (by decide +kernel)
theorem a576 : Covers 99999901373989650437 99999904661611734017 := merge c976 c960 (by decide +kernel)
theorem a577 : Covers 99999898190135427077 99999901474318181377 := merge c1008 c992 (by decide +kernel)
end Pilot4096
