module
public import LadderCheck
public import LadderToQuadrillion_L2_22
public import LadderToQuadrillion_L2_23
public import LadderToQuadrillion_L2_24
public import LadderToQuadrillion_L3_11
public import LadderToQuadrillion_L3_12
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1701 : Covers 289295420096517 297378557715457 := merge a1700 a1698 (by decide +kernel)
theorem a1705 : Covers 281313701527557 289395748627457 := merge a1704 a1702 (by decide +kernel)
theorem a1711 : Covers 273320909996037 281414030058497 := merge a1710 a1708 (by decide +kernel)
theorem a1715 : Covers 265331348078597 273421238526977 := merge a1714 a1712 (by decide +kernel)
theorem a1720 : Covers 257352649408517 265431676609537 := merge a1719 a1717 (by decide +kernel)
theorem a1724 : Covers 249365813788677 257452977939457 := merge a1723 a1721 (by decide +kernel)
theorem a1736 : Covers 234996086341637 243078636758017 := merge a1735 a1733 (by decide +kernel)
theorem a1741 : Covers 227005559734277 235096414872577 := merge a1740 a1738 (by decide +kernel)
end LadderToQuadrillion
