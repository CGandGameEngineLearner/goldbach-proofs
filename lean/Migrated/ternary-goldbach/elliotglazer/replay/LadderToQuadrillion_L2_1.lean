module
public import LadderCheck
public import LadderToQuadrillion_L1_2
public import LadderToQuadrillion_L1_3
public import LadderToQuadrillion_L1_4
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1280 : Covers 966477251346437 969764579828737 := merge c320 c304 (by decide +kernel)
theorem a1281 : Covers 961687356178437 964981185831937 := merge c368 c352 (by decide +kernel)
theorem a1284 : Covers 958489786580997 961787684709377 := merge c400 c384 (by decide +kernel)
theorem a1285 : Covers 953695277678597 956991162541057 := merge c448 c432 (by decide +kernel)
theorem a1289 : Covers 950496198131717 953795606209537 := merge c480 c464 (by decide +kernel)
theorem a1290 : Covers 945707687084037 949000635933697 := merge c528 c512 (by decide +kernel)
theorem a1293 : Covers 942514605391877 945808015614977 := merge c560 c544 (by decide +kernel)
theorem a1294 : Covers 937719299571717 941017407415297 := merge c608 c592 (by decide +kernel)
end LadderToQuadrillion
