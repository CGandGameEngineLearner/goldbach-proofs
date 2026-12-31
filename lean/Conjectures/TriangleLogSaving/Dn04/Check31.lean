import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit127997 (h : RowsOK allRows) : hits 127997 [583666598,1360590264,1606344504,1973476148] :=
  quick_ok h (v := 105394) (errs := [(363273888,61602),(2934953364,773000),(1858918833,256724),(1928275083,29166),(1473245748,112759),(1936338894,123296),(1881940169,35060),(105981794,121783),(3365681393,35095),(3350321753,43158),(457351683,94424),(1941074783,52520),(959319669,45896),(720221273,342534),(3322546404,249)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit288947 (h : RowsOK allRows) : hits 288947 [187216964,897570594,2164831184,2829409284] :=
  quick_ok h (v := 162582) (errs := [(2901874029,796434),(3198166608,61484),(123770528,371695),(2212507439,444607),(1706622194,99788),(1915241928,31364),(183460653,117042),(800773349,45248),(2960652174,647827),(2486779094,88422),(412595624,132942),(1609186103,254708)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit440863 (h : RowsOK allRows) : hits 440863 [2776904403] :=
  quick_ok h (v := 342546) (errs := [(2981905698,475387),(2928122544,175),(1386863364,482216),(2033169588,573774),(528503103,271400),(2657871393,193278),(1280175584,51236),(1235207558,67723)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit590669 (h : RowsOK allRows) : hits 590669 [3398449989] :=
  quick_ok h (v := 256704) (errs := [(2095499469,150583)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit746183 (h : RowsOK allRows) : hits 746183 [2512646379] :=
  quick_ok h (v := 472185) (errs := [(706008578,47046),(1243877763,28699),(1597079838,56634),(258916203,106962)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1095979 (h : RowsOK allRows) : hits 1095979 [912646074] :=
  quick_ok h (v := 666091) (errs := [(1568662293,34099),(648039933,43122),(3269000924,523940)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1704971 (h : RowsOK allRows) : hits 1704971 [1486574894] :=
  quick_ok h (v := 1275123) (errs := [(794475374,388002),(1525907933,861402),(936106673,163687)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2344627 (h : RowsOK allRows) : hits 2344627 [283683573] :=
  quick_ok h (v := 1027248) (errs := [(3069100449,526328)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3157579 (h : RowsOK allRows) : hits 3157579 [413233013] :=
  quick_ok h (v := 1281853) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4500007 (h : RowsOK allRows) : hits 4500007 [2070950903,3255173768] :=
  quick_ok h (v := 1976077) (errs := [(3359394953,155336)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit6019193 (h : RowsOK allRows) : hits 6019193 [1148254889,3118202654] :=
  quick_ok h (v := 1048899) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
