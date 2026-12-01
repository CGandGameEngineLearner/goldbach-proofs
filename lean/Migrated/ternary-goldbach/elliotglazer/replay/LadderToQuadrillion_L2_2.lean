module
public import LadderCheck
public import LadderToQuadrillion_L1_4
public import LadderToQuadrillion_L1_5
public import LadderToQuadrillion_L1_6
public import LadderToQuadrillion_L1_7
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1300 : Covers 934524498214917 937819628102657 := merge c640 c624 (by decide +kernel)
theorem a1301 : Covers 931332213440517 934624826745857 := merge c672 c656 (by decide +kernel)
theorem a1303 : Covers 928137999286277 931432541971457 := merge c704 c688 (by decide +kernel)
theorem a1304 : Covers 923354982776837 926645624759297 := merge c752 c736 (by decide +kernel)
theorem a1308 : Covers 920157790666757 923455311307777 := merge c784 c768 (by decide +kernel)
theorem a1309 : Covers 915364330340357 918659502171137 := merge c832 c816 (by decide +kernel)
theorem a1312 : Covers 912169822584837 915464658871297 := merge c864 c848 (by decide +kernel)
theorem a1313 : Covers 907378081923077 910674092614657 := merge c912 c896 (by decide +kernel)
end LadderToQuadrillion
