module
public import LadderCheck
public import LadderToQuadrillion_L1_21
public import LadderToQuadrillion_L1_22
public import LadderToQuadrillion_L1_23
public import LadderToQuadrillion_L1_24
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1435 : Covers 717335258202117 720621831709697 := merge c2816 c2800 (by decide +kernel)
theorem a1436 : Covers 712543811141637 715838941029377 := merge c2864 c2848 (by decide +kernel)
theorem a1439 : Covers 709349093670917 712644139672577 := merge c2896 c2880 (by decide +kernel)
theorem a1440 : Covers 704553997565957 707850050200577 := merge c2944 c2928 (by decide +kernel)
theorem a1444 : Covers 701364858519557 704654326096897 := merge c2976 c2960 (by decide +kernel)
theorem a1445 : Covers 696572404826117 699865647277057 := merge c3024 c3008 (by decide +kernel)
theorem a1448 : Covers 693376596836357 696672733357057 := merge c3056 c3040 (by decide +kernel)
theorem a1449 : Covers 688587288870917 691879818290177 := merge c3104 c3088 (by decide +kernel)
end LadderToQuadrillion
