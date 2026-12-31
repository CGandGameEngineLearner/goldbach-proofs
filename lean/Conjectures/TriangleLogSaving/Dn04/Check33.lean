import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit127921 (h : RowsOK allRows) : hits 127921 [300315804,2064176769,2880354453] :=
  quick_ok h (v := 107981) (errs := [(1620930504,76855),(1920946953,26779),(3043453728,51764),(2299251054,99176),(2049507558,251),(2692780563,79496),(2514628314,271578),(3080080838,39596),(485970879,194408),(3380653484,802399),(403164288,31686),(1050102489,46364),(879967559,687463),(3231497598,537114)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit257381 (h : RowsOK allRows) : hits 257381 [2309487159] :=
  quick_ok h (v := 193520) (errs := [(3173301789,1418394),(744912054,144366),(708621333,277374),(1117511754,848982),(218310528,286087),(3134135883,150762),(1516194923,221479),(3328715919,191778),(2516120108,35144),(1538373683,54042),(529697544,56984),(1653165609,652255)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit383077 (h : RowsOK allRows) : hits 383077 [1236670799] :=
  quick_ok h (v := 380615) (errs := [(665886069,26708),(485421708,36546),(3057418233,321583),(1920828774,242106),(109240094,51655),(2582768283,110563),(2196644214,538675),(1595578854,44924),(1499078544,47275)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit533671 (h : RowsOK allRows) : hits 533671 [253882829] :=
  quick_ok h (v := 436089) (errs := [(2391235184,670388),(2418008579,370038)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit687179 (h : RowsOK allRows) : hits 687179 [944363264,1006820243,1704383238,2019760244,3219574778] :=
  quick_ok h (v := 401621) (errs := [(254359238,39919),(2528959883,366726)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit974653 (h : RowsOK allRows) : hits 974653 [2678247194] :=
  quick_ok h (v := 527507) (errs := [(319586934,127363)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1413521 (h : RowsOK allRows) : hits 1413521 [1503663653] :=
  quick_ok h (v := 1345222) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2102341 (h : RowsOK allRows) : hits 2102341 [688648034] :=
  quick_ok h (v := 907234) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2762197 (h : RowsOK allRows) : hits 2762197 [370725399] :=
  quick_ok h (v := 274748) (errs := [(2866772864,97338),(1820878824,717079)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4024183 (h : RowsOK allRows) : hits 4024183 [1606344504] :=
  quick_ok h (v := 3283535) (errs := [(1246350294,684859),(1032728258,60835)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5358809 (h : RowsOK allRows) : hits 5358809 [1471828839] :=
  quick_ok h (v := 1980957) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit7477741 (h : RowsOK allRows) : hits 7477741 [2781109739,3332305478] :=
  quick_ok h (v := 2345416) (errs := [(2958418428,42008)]) (by decide) (by decide) (by decide +kernel)

end JD4
end
