module
public import LadderCheck
public import Pilot4096_L1_0
public import Pilot4096_L1_1
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a520 : Covers 99999997020268920837 100000000309694555137 := merge c16 c0 (by decide +kernel)
theorem a521 : Covers 99999993833646456837 99999997120597451777 := merge c48 c32 (by decide +kernel)
theorem a523 : Covers 99999990654028480517 99999993933974987777 := merge c80 c64 (by decide +kernel)
theorem a524 : Covers 99999987464260288517 99999990754357011457 := merge c112 c96 (by decide +kernel)
theorem a527 : Covers 99999984279273603077 99999987564588819457 := merge c144 c128 (by decide +kernel)
theorem a528 : Covers 99999981087617974277 99999984379602134017 := merge c176 c160 (by decide +kernel)
theorem a530 : Covers 99999977896885092357 99999981187946505217 := merge c208 c192 (by decide +kernel)
theorem a531 : Covers 99999974707368558597 99999977997213623297 := merge c240 c224 (by decide +kernel)
end Pilot4096
