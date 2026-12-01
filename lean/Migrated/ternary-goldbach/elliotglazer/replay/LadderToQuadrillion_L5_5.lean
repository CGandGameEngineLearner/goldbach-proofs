module
public import LadderCheck
public import LadderToQuadrillion_L3_10
public import LadderToQuadrillion_L4_10
public import LadderToQuadrillion_L4_8
public import LadderToQuadrillion_L4_9
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1658 : Covers 361188642783237 375666919597057 := merge a1657 a1653 (by decide +kernel)
theorem a1667 : Covers 345213839081477 361288971314177 := merge a1666 a1662 (by decide +kernel)
theorem a1677 : Covers 329230940372997 345314167612417 := merge a1676 a1672 (by decide +kernel)
theorem a1686 : Covers 313255046152197 329331268903937 := merge a1685 a1681 (by decide +kernel)
theorem a1697 : Covers 297278229184517 313355374683137 := merge a1696 a1692 (by decide +kernel)
theorem a1706 : Covers 281313701527557 297378557715457 := merge a1705 a1701 (by decide +kernel)
theorem a1716 : Covers 265331348078597 281414030058497 := merge a1715 a1711 (by decide +kernel)
theorem a1725 : Covers 249365813788677 265431676609537 := merge a1724 a1720 (by decide +kernel)
end LadderToQuadrillion
