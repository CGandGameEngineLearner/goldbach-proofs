module
public import LadderCheck
public import Pilot4096_L1_16
public import Pilot4096_L1_17
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a647 : Covers 99999792995145613317 99999796282222437377 := merge c2064 c2048 (by decide +kernel)
theorem a648 : Covers 99999789811501105157 99999793095474144257 := merge c2096 c2080 (by decide +kernel)
theorem a650 : Covers 99999786626011103237 99999789911829636097 := merge c2128 c2112 (by decide +kernel)
theorem a651 : Covers 99999783439514468357 99999786726339634177 := merge c2160 c2144 (by decide +kernel)
theorem a654 : Covers 99999780248907415557 99999783539842999297 := merge c2192 c2176 (by decide +kernel)
theorem a655 : Covers 99999777064382103557 99999780349235946497 := merge c2224 c2208 (by decide +kernel)
theorem a657 : Covers 99999773880947310597 99999777164710634497 := merge c2256 c2240 (by decide +kernel)
theorem a658 : Covers 99999770686733156357 99999773981275841537 := merge c2288 c2272 (by decide +kernel)
end Pilot4096
