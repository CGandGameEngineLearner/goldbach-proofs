module
public import LadderCheck
public import LadderToQuadrillion_L1_19
public import LadderToQuadrillion_L1_20
public import LadderToQuadrillion_L1_21
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1417 : Covers 747670855483397 750964223763457 := merge c2512 c2496 (by decide +kernel)
theorem a1418 : Covers 744475928297477 747771184014337 := merge c2544 c2528 (by decide +kernel)
theorem a1420 : Covers 741280497795077 744576256828417 := merge c2576 c2560 (by decide +kernel)
theorem a1421 : Covers 736496390766597 739786864976897 := merge c2624 c2608 (by decide +kernel)
theorem a1425 : Covers 733301337751557 736596719297537 := merge c2656 c2640 (by decide +kernel)
theorem a1426 : Covers 728508842115077 731804139774977 := merge c2704 c2688 (by decide +kernel)
theorem a1429 : Covers 725314208530437 728609170646017 := merge c2736 c2720 (by decide +kernel)
theorem a1430 : Covers 720521503178757 723819107705857 := merge c2784 c2768 (by decide +kernel)
end LadderToQuadrillion
