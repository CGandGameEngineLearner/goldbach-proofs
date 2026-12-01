module
public import LadderCheck
public import LadderToQuadrillion_L1_10
public import LadderToQuadrillion_L1_11
public import LadderToQuadrillion_L1_12
public import LadderToQuadrillion_L1_13
public import LadderToQuadrillion_L1_14
public import LadderToQuadrillion_L2_4
public import LadderToQuadrillion_L2_5
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1341 : Covers 869049567281157 875533542614017 := merge a1340 a1339 (by decide +kernel)
theorem a1344 : Covers 861068184256517 865953039246337 := merge a1343 c1344 (by decide +kernel)
theorem a1349 : Covers 853081306693637 857975640810497 := merge a1348 c1424 (by decide +kernel)
theorem a1353 : Covers 845090318712837 849984317285377 := merge a1352 c1504 (by decide +kernel)
theorem a1359 : Covers 837105034985477 841994335937537 := merge a1358 c1584 (by decide +kernel)
theorem a1363 : Covers 829125874941957 834013330400257 := merge a1362 c1664 (by decide +kernel)
theorem a1368 : Covers 821139249037317 826030227710977 := merge a1367 c1744 (by decide +kernel)
theorem a1372 : Covers 813154091139077 818045363414017 := merge a1371 c1824 (by decide +kernel)
end LadderToQuadrillion
