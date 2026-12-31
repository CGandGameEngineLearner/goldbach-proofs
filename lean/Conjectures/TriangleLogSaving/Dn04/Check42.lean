import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit173249 (h : RowsOK allRows) : hits 173249 [110283128,1031473034,1051346723,2139177194,3038884224] :=
  quick_ok h (v := 66640) (errs := [(943437569,114414),(1373813058,27894),(1883858114,82088),(1787704919,663846),(2647886204,48486),(1062979379,30354),(3316627344,149336),(1335475083,54174),(1007712948,44995),(2461420334,548995),(1396483704,74528)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit212167 (h : RowsOK allRows) : hits 212167 [898720338,1031473034,1451563694] :=
  quick_ok h (v := 127929) (errs := [(2457235274,138487),(1485362093,183235),(2830500873,84896),(2176538333,41503),(1085819709,88100),(892111238,27823),(3084857183,810464),(2145593874,275180),(278524274,320876),(1934243619,727962),(2622969624,896106),(1535613749,138427)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit347233 (h : RowsOK allRows) : hits 347233 [102722004,930437013,1486574894,2938008834,3251560233] :=
  quick_ok h (v := 146305) (errs := [(2192370198,37579),(306895008,60548),(2435692068,54943),(482377058,445255),(2110770443,1126326),(616061763,57714)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit466853 (h : RowsOK allRows) : hits 466853 [195640694] :=
  quick_ok h (v := 66429) (errs := [(1641951288,1083283),(2930465568,47622),(2756188743,518334)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit638117 (h : RowsOK allRows) : hits 638117 [1189592534] :=
  quick_ok h (v := 459134) (errs := [(244016253,850975),(1533012593,227382),(731650754,123044)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1457333 (h : RowsOK allRows) : hits 1457333 [1029083603] :=
  quick_ok h (v := 425747) (errs := [(1088603859,769542),(387013218,33955),(266054579,34302),(3224440569,94723),(2697729888,116682)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1563047 (h : RowsOK allRows) : hits 1563047 [2041055798] :=
  quick_ok h (v := 253325) (errs := [(307263219,477)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2191513 (h : RowsOK allRows) : hits 2191513 [1570935933] :=
  quick_ok h (v := 715398) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3009317 (h : RowsOK allRows) : hits 3009317 [1585730648] :=
  quick_ok h (v := 992784) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4221421 (h : RowsOK allRows) : hits 4221421 [2748468723] :=
  quick_ok h (v := 4191760) (errs := [(2984977644,116)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5748557 (h : RowsOK allRows) : hits 5748557 [1697866664,2390852363] :=
  quick_ok h (v := 248281) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit9138851 (h : RowsOK allRows) : hits 9138851 [2863181729,3137347259] :=
  quick_ok h (v := 2598623) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
