module
public import LadderCheck
public import LadderToQuadrillion_L1_73
public import LadderToQuadrillion_L1_74
public import LadderToQuadrillion_L1_75
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1845 : Covers 59264647299077 62562084054017 := merge c9408 c9392 (by decide +kernel)
theorem a1846 : Covers 54470348111877 57767868752897 := merge c9456 c9440 (by decide +kernel)
theorem a1849 : Covers 51282299584517 54570676642817 := merge c9488 c9472 (by decide +kernel)
theorem a1850 : Covers 46489384517637 49786150183937 := merge c9536 c9520 (by decide +kernel)
theorem a1854 : Covers 43296973914117 46589713048577 := merge c9568 c9552 (by decide +kernel)
theorem a1855 : Covers 38502716669957 41796504380417 := merge c9616 c9600 (by decide +kernel)
theorem a1858 : Covers 35311228813317 38603045200897 := merge c9648 c9632 (by decide +kernel)
theorem a1859 : Covers 30519907581957 33812982260737 := merge c9696 c9680 (by decide +kernel)
end LadderToQuadrillion
