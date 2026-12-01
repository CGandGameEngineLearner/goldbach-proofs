module
public import LadderCheck
public import Pilot4096_L1_8
public import Pilot4096_L1_9
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a583 : Covers 99999894998983114757 99999898290463958017 := merge c1040 c1024 (by decide +kernel)
theorem a584 : Covers 99999891813996429317 99999895099311645697 := merge c1072 c1056 (by decide +kernel)
theorem a586 : Covers 99999888628045053957 99999891914324960257 := merge c1104 c1088 (by decide +kernel)
theorem a587 : Covers 99999885439535153157 99999888728373584897 := merge c1136 c1120 (by decide +kernel)
theorem a590 : Covers 99999882257400594437 99999885539863684097 := merge c1168 c1152 (by decide +kernel)
theorem a591 : Covers 99999879068639035397 99999882357729125377 := merge c1200 c1184 (by decide +kernel)
theorem a593 : Covers 99999875882016571397 99999879168967566337 := merge c1232 c1216 (by decide +kernel)
theorem a594 : Covers 99999872695394107397 99999875982345102337 := merge c1264 c1248 (by decide +kernel)
end Pilot4096
