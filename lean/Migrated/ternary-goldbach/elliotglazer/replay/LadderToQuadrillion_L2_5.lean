module
public import LadderCheck
public import LadderToQuadrillion_L1_12
public import LadderToQuadrillion_L1_13
public import LadderToQuadrillion_L1_14
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1357 : Covers 841894007406597 845190647243777 := merge c1568 c1552 (by decide +kernel)
theorem a1358 : Covers 837105034985477 840398277436417 := merge c1616 c1600 (by decide +kernel)
theorem a1361 : Covers 833913001869317 837205363516417 := merge c1648 c1632 (by decide +kernel)
theorem a1362 : Covers 829125874941957 832417565500417 := merge c1696 c1680 (by decide +kernel)
theorem a1366 : Covers 825929899180037 829226203472897 := merge c1728 c1712 (by decide +kernel)
theorem a1367 : Covers 821139249037317 824431568741377 := merge c1776 c1760 (by decide +kernel)
theorem a1370 : Covers 817945034883077 821239577568257 := merge c1808 c1792 (by decide +kernel)
theorem a1371 : Covers 813154091139077 816450521261057 := merge c1856 c1840 (by decide +kernel)
end LadderToQuadrillion
