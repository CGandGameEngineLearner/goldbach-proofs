module
public import LadderCheck
public import LadderToQuadrillion_L1_46
public import LadderToQuadrillion_L1_47
public import LadderToQuadrillion_L1_48
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1630 : Covers 404328275771397 407624622007297 := merge c5952 c5936 (by decide +kernel)
theorem a1631 : Covers 399529153134597 402828183725057 := merge c6000 c5984 (by decide +kernel)
theorem a1634 : Covers 396331709366277 399629481665537 := merge c6032 c6016 (by decide +kernel)
theorem a1635 : Covers 391539968704517 394833588642817 := merge c6080 c6064 (by decide +kernel)
theorem a1639 : Covers 388347096727557 391640297235457 := merge c6112 c6096 (by decide +kernel)
theorem a1640 : Covers 383555985211397 386847717712897 := merge c6160 c6144 (by decide +kernel)
theorem a1643 : Covers 380361687171077 383656313742337 := merge c6192 c6176 (by decide +kernel)
theorem a1644 : Covers 375566591066117 378861720953857 := merge c6240 c6224 (by decide +kernel)
end LadderToQuadrillion
