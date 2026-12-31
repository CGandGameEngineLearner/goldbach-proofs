import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit110587 (h : RowsOK allRows) : hits 110587 [652645434,1693648283,2118302363,2724161118,2943834318] :=
  quick_ok h (v := 5255) (errs := [(2199007164,109615),(1663078853,800888),(2089881504,40940),(2811682853,198907),(2572103993,185899),(1718862119,130927),(3399626514,300284),(150051228,52242),(3386024313,451616),(1392693638,123560),(298372104,71562),(188732969,772880),(3390937559,40999),(2514377579,102),(2133207899,52675),(1949830944,100482),(1364651958,53599),(2969245619,74598)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit281117 (h : RowsOK allRows) : hits 281117 [788072588,2308353324] :=
  quick_ok h (v := 129531) (errs := [(1714262853,85926),(2097987558,54258),(77689929,1442046),(2172483563,1022300),(2694708699,897198),(276259148,117259),(1893525249,53036),(490088568,73580),(1831860009,200420)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit443147 (h : RowsOK allRows) : hits 443147 [1786356798,2965024013] :=
  quick_ok h (v := 165232) (errs := [(1342115894,258294),(1591268313,239407),(2246343384,54618),(2508582603,102163),(495912734,32108)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit633559 (h : RowsOK allRows) : hits 633559 [926023089] :=
  quick_ok h (v := 163527) (errs := [(1503844008,29514),(344431038,41696),(1424000463,40687),(1794647589,106698),(609892259,63678)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit790879 (h : RowsOK allRows) : hits 790879 [1403167514,1877493804,1961125868] :=
  quick_ok h (v := 420617) (errs := [(229100858,93776),(79034958,41502),(2237142639,51379)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1116077 (h : RowsOK allRows) : hits 1116077 [1277307533] :=
  quick_ok h (v := 592305) (errs := [(1754988489,76279),(1266146763,91988),(1951258188,177846)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1742539 (h : RowsOK allRows) : hits 1742539 [1403167514] :=
  quick_ok h (v := 477617) (errs := [(2845953668,32358)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2428189 (h : RowsOK allRows) : hits 2428189 [2492035964] :=
  quick_ok h (v := 835352) (errs := [(1795240724,683780),(1819522614,53024),(2657247819,54968),(1656738948,44215)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3461951 (h : RowsOK allRows) : hits 3461951 [2647110743] :=
  quick_ok h (v := 638553) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4766383 (h : RowsOK allRows) : hits 4766383 [310029039,957906654] :=
  quick_ok h (v := 3884372) (errs := [(1477792874,88698),(1382465214,108463)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit6278681 (h : RowsOK allRows) : hits 6278681 [81208304,828371343] :=
  quick_ok h (v := 5460968) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
