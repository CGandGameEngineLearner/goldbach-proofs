module
public import LadderCheck
public import LadderToQuadrillion_L1_31
public import LadderToQuadrillion_L1_32
public import LadderToQuadrillion_L1_33
public import LadderToQuadrillion_L1_34
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1512 : Covers 592752601464837 596043033732097 := merge c4064 c4048 (by decide +kernel)
theorem a1513 : Covers 587961280233477 591254103254017 := merge c4112 c4096 (by decide +kernel)
theorem a1516 : Covers 584762704003077 588061608764417 := merge c4144 c4128 (by decide +kernel)
theorem a1517 : Covers 579979519721477 583270497248257 := merge c4192 c4176 (by decide +kernel)
theorem a1521 : Covers 576779978801157 580079848252417 := merge c4224 c4208 (by decide +kernel)
theorem a1522 : Covers 571988867284997 575281270875137 := merge c4272 c4256 (by decide +kernel)
theorem a1525 : Covers 568795072561157 572089195815937 := merge c4304 c4288 (by decide +kernel)
theorem a1526 : Covers 564007526203397 567300558939137 := merge c4352 c4336 (by decide +kernel)
end LadderToQuadrillion
