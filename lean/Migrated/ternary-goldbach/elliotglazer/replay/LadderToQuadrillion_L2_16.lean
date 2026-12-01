module
public import LadderCheck
public import LadderToQuadrillion_L1_39
public import LadderToQuadrillion_L1_40
public import LadderToQuadrillion_L1_41
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1574 : Covers 496945386749957 500238419485697 := merge c5024 c5008 (by decide +kernel)
theorem a1575 : Covers 493747859095557 497045715280897 := merge c5056 c5040 (by decide +kernel)
theorem a1577 : Covers 490553057738757 493848187626497 := merge c5088 c5072 (by decide +kernel)
theorem a1578 : Covers 485762323709957 489054307869697 := merge c5136 c5120 (by decide +kernel)
theorem a1582 : Covers 482569787277317 485862652240897 := merge c5168 c5152 (by decide +kernel)
theorem a1583 : Covers 477777711071237 481071708496897 := merge c5216 c5200 (by decide +kernel)
theorem a1586 : Covers 474587187904517 477878039602177 := merge c5248 c5232 (by decide +kernel)
theorem a1587 : Covers 469798551027717 473092129022977 := merge c5296 c5280 (by decide +kernel)
end LadderToQuadrillion
