module
public import LadderCheck
public import Pilot4096_L4_0
public import Pilot4096_L4_1
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a534 : Covers 99999974707368558597 100000000309694555137 := merge a533 a526 (by decide +kernel)
theorem a549 : Covers 99999949192368750597 99999974807697089537 := merge a548 a541 (by decide +kernel)
theorem a565 : Covers 99999923688064417797 99999949292697281537 := merge a564 a557 (by decide +kernel)
theorem a580 : Covers 99999898190135427077 99999923788392948737 := merge a579 a572 (by decide +kernel)
theorem a597 : Covers 99999872695394107397 99999898290463958017 := merge a596 a589 (by decide +kernel)
theorem a612 : Covers 99999847187734331397 99999872795722638337 := merge a611 a604 (by decide +kernel)
theorem a628 : Covers 99999821679655124997 99999847288062862337 := merge a627 a620 (by decide +kernel)
theorem a643 : Covers 99999796181893906437 99999821779983655937 := merge a642 a635 (by decide +kernel)
end Pilot4096
