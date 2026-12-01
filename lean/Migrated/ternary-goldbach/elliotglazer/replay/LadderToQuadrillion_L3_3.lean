module
public import LadderCheck
public import LadderToQuadrillion_L1_15
public import LadderToQuadrillion_L1_16
public import LadderToQuadrillion_L1_17
public import LadderToQuadrillion_L1_18
public import LadderToQuadrillion_L1_19
public import LadderToQuadrillion_L2_6
public import LadderToQuadrillion_L2_7
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1379 : Covers 806768389128197 813254419670017 := merge a1378 a1377 (by decide +kernel)
theorem a1382 : Covers 798780379103237 803670141428737 := merge a1381 c1968 (by decide +kernel)
theorem a1387 : Covers 790792662679557 795688548688897 := merge a1386 c2048 (by decide +kernel)
theorem a1391 : Covers 782806246490117 787698441511937 := merge a1390 c2128 (by decide +kernel)
theorem a1397 : Covers 774820627218437 779708166562817 := merge a1396 c2208 (by decide +kernel)
theorem a1401 : Covers 766833665769477 771724183069697 := merge a1400 c2288 (by decide +kernel)
theorem a1406 : Covers 758848675643397 763737137734657 := merge a1405 c2368 (by decide +kernel)
theorem a1410 : Covers 750863895232517 755756425798657 := merge a1409 c2448 (by decide +kernel)
end LadderToQuadrillion
