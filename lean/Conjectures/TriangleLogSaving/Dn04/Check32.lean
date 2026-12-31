import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit125651 (h : RowsOK allRows) : hits 125651 [49025669,1800003203,2309487159,2873534498,2988505163] :=
  quick_ok h (v := 106023) (errs := [(586968449,138103),(1359565599,149155),(2044520049,264354),(2382239088,1148),(1652960684,47298),(54554313,29814),(2583878094,248947),(573775094,248),(3025697859,46124),(1776255164,91448),(3265219514,90787),(489306773,1376),(1454306453,28724),(322190943,41215)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit227399 (h : RowsOK allRows) : hits 227399 [1195598633,2289160424,2446065734] :=
  quick_ok h (v := 48168) (errs := [(2512011444,761804),(1353261674,300199),(1134958634,470408),(926130818,434274),(2457435684,604040),(950007713,34098),(34499339,518108)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit381523 (h : RowsOK allRows) : hits 381523 [513512634,2146721189] :=
  quick_ok h (v := 297964) (errs := [(2816003939,182418),(3211170359,287),(967525004,395528),(885787674,1291566),(377308923,42476)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit506903 (h : RowsOK allRows) : hits 506903 [3007354823,3048108399] :=
  quick_ok h (v := 95422) (errs := [(2258964659,209298),(1855872543,109736),(2530053533,261799)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit685973 (h : RowsOK allRows) : hits 685973 [2556429608,3197814363] :=
  quick_ok h (v := 14688) (errs := [(1395796008,90498),(2815041429,86538)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit953621 (h : RowsOK allRows) : hits 953621 [2474794088] :=
  quick_ok h (v := 940887) (errs := [(3304444358,558798),(1573622243,158394),(1845665799,328722)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1408217 (h : RowsOK allRows) : hits 1408217 [156045944] :=
  quick_ok h (v := 1069504) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2070811 (h : RowsOK allRows) : hits 2070811 [926023089,1832576984] :=
  quick_ok h (v := 144743) (errs := [(1166698488,40040),(2691963549,62562)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2746169 (h : RowsOK allRows) : hits 2746169 [2588426598] :=
  quick_ok h (v := 1325166) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3989329 (h : RowsOK allRows) : hits 3989329 [2733121974] :=
  quick_ok h (v := 1818778) (errs := [(1679939118,346387)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5291639 (h : RowsOK allRows) : hits 5291639 [2991027239] :=
  quick_ok h (v := 4868907) (errs := [(3069590424,132739)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit7339313 (h : RowsOK allRows) : hits 7339313 [747688944] :=
  quick_ok h (v := 5098904) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
