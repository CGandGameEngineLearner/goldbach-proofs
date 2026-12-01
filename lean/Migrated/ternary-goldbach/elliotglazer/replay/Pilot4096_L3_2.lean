module
public import LadderCheck
public import Pilot4096_L2_4
public import Pilot4096_L2_5
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a585 : Covers 99999891813996429317 99999898290463958017 := merge a584 a583 (by decide +kernel)
theorem a588 : Covers 99999885439535153157 99999891914324960257 := merge a587 a586 (by decide +kernel)
theorem a592 : Covers 99999879068639035397 99999885539863684097 := merge a591 a590 (by decide +kernel)
theorem a595 : Covers 99999872695394107397 99999879168967566337 := merge a594 a593 (by decide +kernel)
theorem a600 : Covers 99999866321142546437 99999872795722638337 := merge a599 a598 (by decide +kernel)
theorem a603 : Covers 99999859949407567877 99999866421471077377 := merge a602 a601 (by decide +kernel)
theorem a607 : Covers 99999853564628303877 99999860049736098817 := merge a606 a605 (by decide +kernel)
theorem a610 : Covers 99999847187734331397 99999853664956834817 := merge a609 a608 (by decide +kernel)
end Pilot4096
