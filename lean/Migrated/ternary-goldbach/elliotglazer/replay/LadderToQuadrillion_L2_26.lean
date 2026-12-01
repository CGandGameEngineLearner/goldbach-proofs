module
public import LadderCheck
public import LadderToQuadrillion_L1_63
public import LadderToQuadrillion_L1_64
public import LadderToQuadrillion_L1_65
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1768 : Covers 183856615391237 187151619449857 := merge c8160 c8144 (by decide +kernel)
theorem a1769 : Covers 180662359293957 183956943922177 := merge c8192 c8176 (by decide +kernel)
theorem a1771 : Covers 177465628557317 180762687824897 := merge c8224 c8208 (by decide +kernel)
theorem a1772 : Covers 172670280794117 175967046460417 := merge c8272 c8256 (by decide +kernel)
theorem a1776 : Covers 169475018063877 172770609325057 := merge c8304 c8288 (by decide +kernel)
theorem a1777 : Covers 164685039009797 167975555163137 := merge c8352 c8336 (by decide +kernel)
theorem a1780 : Covers 161492376748037 164785367540737 := merge c8384 c8368 (by decide +kernel)
theorem a1781 : Covers 156695686807557 159993417163777 := merge c8432 c8416 (by decide +kernel)
end LadderToQuadrillion
