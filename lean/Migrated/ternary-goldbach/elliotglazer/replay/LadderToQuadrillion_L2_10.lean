module
public import LadderCheck
public import LadderToQuadrillion_L1_24
public import LadderToQuadrillion_L1_25
public import LadderToQuadrillion_L1_26
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1455 : Covers 685394920210437 688687617401857 := merge c3136 c3120 (by decide +kernel)
theorem a1456 : Covers 682203222638597 685495248741377 := merge c3168 c3152 (by decide +kernel)
theorem a1458 : Covers 679005904699397 682303551169537 := merge c3200 c3184 (by decide +kernel)
theorem a1459 : Covers 674211479683077 677510342501377 := merge c3248 c3232 (by decide +kernel)
theorem a1463 : Covers 671014161743877 674311808214017 := merge c3280 c3264 (by decide +kernel)
theorem a1464 : Covers 666225105436677 669518683431937 := merge c3328 c3312 (by decide +kernel)
theorem a1467 : Covers 663030136307717 666325433967617 := merge c3360 c3344 (by decide +kernel)
theorem a1468 : Covers 658236927639557 661532728615937 := merge c3408 c3392 (by decide +kernel)
end LadderToQuadrillion
