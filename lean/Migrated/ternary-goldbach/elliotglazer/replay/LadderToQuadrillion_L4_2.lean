module
public import LadderCheck
public import LadderToQuadrillion_L2_4
public import LadderToQuadrillion_L2_5
public import LadderToQuadrillion_L2_6
public import LadderToQuadrillion_L3_2
public import LadderToQuadrillion_L3_3
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1354 : Covers 845090318712837 853181635224577 := merge a1353 a1351 (by decide +kernel)
theorem a1360 : Covers 837105034985477 845190647243777 := merge a1359 a1357 (by decide +kernel)
theorem a1364 : Covers 829125874941957 837205363516417 := merge a1363 a1361 (by decide +kernel)
theorem a1369 : Covers 821139249037317 829226203472897 := merge a1368 a1366 (by decide +kernel)
theorem a1373 : Covers 813154091139077 821239577568257 := merge a1372 a1370 (by decide +kernel)
theorem a1383 : Covers 798780379103237 806868717659137 := merge a1382 a1380 (by decide +kernel)
theorem a1388 : Covers 790792662679557 798880707634177 := merge a1387 a1385 (by decide +kernel)
theorem a1392 : Covers 782806246490117 790892991210497 := merge a1391 a1389 (by decide +kernel)
end LadderToQuadrillion
