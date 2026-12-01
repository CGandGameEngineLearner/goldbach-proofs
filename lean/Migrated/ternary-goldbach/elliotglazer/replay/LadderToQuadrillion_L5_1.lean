module
public import LadderCheck
public import LadderToQuadrillion_L3_2
public import LadderToQuadrillion_L3_3
public import LadderToQuadrillion_L4_1
public import LadderToQuadrillion_L4_2
public import LadderToQuadrillion_L4_3
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1346 : Covers 861068184256517 875533542614017 := merge a1345 a1341 (by decide +kernel)
theorem a1355 : Covers 845090318712837 861168512787457 := merge a1354 a1350 (by decide +kernel)
theorem a1365 : Covers 829125874941957 845190647243777 := merge a1364 a1360 (by decide +kernel)
theorem a1374 : Covers 813154091139077 829226203472897 := merge a1373 a1369 (by decide +kernel)
theorem a1384 : Covers 798780379103237 813254419670017 := merge a1383 a1379 (by decide +kernel)
theorem a1393 : Covers 782806246490117 798880707634177 := merge a1392 a1388 (by decide +kernel)
theorem a1403 : Covers 766833665769477 782906575021057 := merge a1402 a1398 (by decide +kernel)
theorem a1412 : Covers 750863895232517 766933994300417 := merge a1411 a1407 (by decide +kernel)
end LadderToQuadrillion
