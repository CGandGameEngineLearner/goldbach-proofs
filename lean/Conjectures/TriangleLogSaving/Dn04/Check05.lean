import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit57221 (h : RowsOK allRows) : hits 57221 [484730454,572244129,636308883,692980439,897843308,1208484428,1220855853,1865381508,3251560233,3374299278] :=
  quick_ok h (v := 4152) (errs := [(3259411199,27896),(945359504,54764),(2475643473,55544),(2037971733,56023),(3243961529,35287),(1082312123,168416),(88154469,30524),(2532326718,377106),(1653949913,99799),(2239641303,773707),(2225107169,294056),(74719223,71202),(295935609,103435),(1251400178,75666),(515034818,53096),(3120272493,900584),(2252195468,31254),(1690319703,494106),(1445184939,44886),(324706083,63643),(1566401783,346854),(2013938913,982734),(1266312093,65118),(462093704,71202),(1161117129,37807),(1016507973,214856),(1630546524,26528),(338851359,52926),(336779714,35059),(927334889,111246),(1353310779,1137595),(2004497448,230683),(2308913168,223086),(1795640798,344922),(2688883374,296780),(3221931444,222127),(1341843813,35420),(2096302698,1266403),(2986467029,42078),(2333254859,231835),(2719531064,399140),(2054336939,431828)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit489539 (h : RowsOK allRows) : hits 489539 [2678025593] :=
  quick_ok h (v := 16644) (errs := [(1587736493,812346),(1294013093,71647),(1117289514,250422),(22276518,31998),(914620368,37196)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit816817 (h : RowsOK allRows) : hits 816817 [1062027953] :=
  quick_ok h (v := 490063) (errs := [(1734683088,75235),(1210286574,59143),(1285018994,27547),(2821659143,51883),(2931929438,393774)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1101697 (h : RowsOK allRows) : hits 1101697 [2895744269] :=
  quick_ok h (v := 940533) (errs := [(707600819,109724),(2589385899,51128),(1230906894,221875),(2085996974,72967),(2026332128,26528),(1131754164,119480)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1332517 (h : RowsOK allRows) : hits 1332517 [1819378353] :=
  quick_ok h (v := 1008462) (errs := [(295391493,112639),(2044986314,553422),(1481331623,219174)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1943867 (h : RowsOK allRows) : hits 1943867 [898720338] :=
  quick_ok h (v := 1532632) (errs := [(1912392918,52064)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2653867 (h : RowsOK allRows) : hits 2653867 [110283128] :=
  quick_ok h (v := 1520649) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3733397 (h : RowsOK allRows) : hits 3733397 [1907399373] :=
  quick_ok h (v := 2302075) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5074423 (h : RowsOK allRows) : hits 5074423 [1802259533,3375330663] :=
  quick_ok h (v := 1874478) (errs := [(50927798,30678)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit6996103 (h : RowsOK allRows) : hits 6996103 [1370686319,2695674893] :=
  quick_ok h (v := 3115514) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
