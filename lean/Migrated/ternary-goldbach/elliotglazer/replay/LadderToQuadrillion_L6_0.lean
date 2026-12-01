module
public import LadderCheck
public import LadderToQuadrillion_L5_0
public import LadderToQuadrillion_L5_1
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1279 : Covers 969664251297797 1000100512654337 := merge a1278 a1269 (by decide +kernel)
theorem a1298 : Covers 937719299571717 969764579828737 := merge a1297 a1288 (by decide +kernel)
theorem a1317 : Covers 907378081923077 937819628102657 := merge a1316 a1307 (by decide +kernel)
theorem a1336 : Covers 875433214083077 907478410454017 := merge a1335 a1326 (by decide +kernel)
theorem a1356 : Covers 845090318712837 875533542614017 := merge a1355 a1346 (by decide +kernel)
theorem a1375 : Covers 813154091139077 845190647243777 := merge a1374 a1365 (by decide +kernel)
theorem a1394 : Covers 782806246490117 813254419670017 := merge a1393 a1384 (by decide +kernel)
theorem a1413 : Covers 750863895232517 782906575021057 := merge a1412 a1403 (by decide +kernel)
end LadderToQuadrillion
