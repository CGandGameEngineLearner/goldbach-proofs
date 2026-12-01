module
public import LadderCheck
public import LadderToQuadrillion_L1_56
public import LadderToQuadrillion_L1_57
public import LadderToQuadrillion_L1_58
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1708 : Covers 278118396854277 281414030058497 := merge c7216 c7200 (by decide +kernel)
theorem a1709 : Covers 273320909996037 276619563099137 := merge c7264 c7248 (by decide +kernel)
theorem a1712 : Covers 270128709107717 273421238526977 := merge c7296 c7280 (by decide +kernel)
theorem a1713 : Covers 265331348078597 268628533175297 := merge c7344 c7328 (by decide +kernel)
theorem a1717 : Covers 262140363538437 265431676609537 := merge c7376 c7360 (by decide +kernel)
theorem a1718 : Covers 257352649408517 260646395175937 := merge c7424 c7408 (by decide +kernel)
theorem a1721 : Covers 254156002557957 257452977939457 := merge c7456 c7440 (by decide +kernel)
theorem a1722 : Covers 249365813788677 252660901733377 := merge c7504 c7488 (by decide +kernel)
end LadderToQuadrillion
