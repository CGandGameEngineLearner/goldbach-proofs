module
public import LadderCheck
public import LadderToQuadrillion_L1_36
public import LadderToQuadrillion_L1_37
public import LadderToQuadrillion_L1_38
public import LadderToQuadrillion_L1_39
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1551 : Covers 528883627589637 532179638281217 := merge c4704 c4688 (by decide +kernel)
theorem a1552 : Covers 524086266560517 527386429613057 := merge c4752 c4736 (by decide +kernel)
theorem a1555 : Covers 520894443159557 524186595091457 := merge c4784 c4768 (by decide +kernel)
theorem a1556 : Covers 516099766484997 519396406322177 := merge c4832 c4816 (by decide +kernel)
theorem a1560 : Covers 512909956349957 516200095015937 := merge c4864 c4848 (by decide +kernel)
theorem a1561 : Covers 508120816156677 511413890835457 := merge c4912 c4896 (by decide +kernel)
theorem a1564 : Covers 504928866926597 508221144687617 := merge c4944 c4928 (by decide +kernel)
theorem a1565 : Covers 500138090954757 503431165633537 := merge c4992 c4976 (by decide +kernel)
end LadderToQuadrillion
