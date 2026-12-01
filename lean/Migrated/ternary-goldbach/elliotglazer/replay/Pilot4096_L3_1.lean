module
public import LadderCheck
public import Pilot4096_L2_2
public import Pilot4096_L2_3
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a553 : Covers 99999942820717658117 99999949292697281537 := merge a552 a551 (by decide +kernel)
theorem a556 : Covers 99999936443991457797 99999942921046189057 := merge a555 a554 (by decide +kernel)
theorem a560 : Covers 99999930065168105477 99999936544319988737 := merge a559 a558 (by decide +kernel)
theorem a563 : Covers 99999923688064417797 99999930165496636417 := merge a562 a561 (by decide +kernel)
theorem a568 : Covers 99999917313267597317 99999923788392948737 := merge a567 a566 (by decide +kernel)
theorem a571 : Covers 99999910940022669317 99999917413596128257 := merge a570 a569 (by decide +kernel)
theorem a575 : Covers 99999904561283203077 99999911040351200257 := merge a574 a573 (by decide +kernel)
theorem a578 : Covers 99999898190135427077 99999904661611734017 := merge a577 a576 (by decide +kernel)
end Pilot4096
