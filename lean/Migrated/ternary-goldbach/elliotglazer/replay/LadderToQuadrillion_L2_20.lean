module
public import LadderCheck
public import LadderToQuadrillion_L1_48
public import LadderToQuadrillion_L1_49
public import LadderToQuadrillion_L1_50
public import LadderToQuadrillion_L1_51
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1651 : Covers 372378878083077 375666919597057 := merge c6272 c6256 (by decide +kernel)
theorem a1652 : Covers 369181685972997 372479206614017 := merge c6304 c6288 (by decide +kernel)
theorem a1654 : Covers 365986968502277 369282014503937 := merge c6336 c6320 (by decide +kernel)
theorem a1655 : Covers 361188642783237 364488050861057 := merge c6384 c6368 (by decide +kernel)
theorem a1659 : Covers 357992667021317 361288971314177 := merge c6416 c6400 (by decide +kernel)
theorem a1660 : Covers 353198367834117 356495469044737 := merge c6464 c6448 (by decide +kernel)
theorem a1663 : Covers 350000672407557 353298696365057 := merge c6496 c6480 (by decide +kernel)
theorem a1664 : Covers 345213839081477 348505697412097 := merge c6544 c6528 (by decide +kernel)
end LadderToQuadrillion
