import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit160583 (h : RowsOK allRows) : hits 160583 [1233155354,1394013798,2028522953,2315760218,2469644454] :=
  quick_ok h (v := 17716) (errs := [(1478319873,713586),(1166398548,648655),(776296719,477187),(1111387718,29658),(2862155028,102),(1217097054,40974),(1076586929,189246),(3032969618,189895),(2885026953,138)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit190667 (h : RowsOK allRows) : hits 190667 [2792405229] :=
  quick_ok h (v := 72616) (errs := [(1093257648,117464),(3357732884,41504),(2043217614,176623),(2405351219,220063),(846343883,38384),(166616028,72859),(1264724253,58075),(1590249794,53539),(844169823,29622)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit346627 (h : RowsOK allRows) : hits 346627 [1775221173] :=
  quick_ok h (v := 45559) (errs := [(1605373943,239142),(2474084613,29660),(2212601039,47516),(1192887813,107540),(1330215513,356647),(664691673,55255),(381497414,746096),(2842832333,729186),(2184651068,77539)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit451637 (h : RowsOK allRows) : hits 451637 [2495058519] :=
  quick_ok h (v := 40712) (errs := [(1773184478,33415),(2825498688,698900),(1387034843,160280),(860132579,44934)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit637711 (h : RowsOK allRows) : hits 637711 [897843308] :=
  quick_ok h (v := 260542) (errs := [(467388383,97604),(1766186343,56263),(1429893299,47564)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1249519 (h : RowsOK allRows) : hits 1249519 [608202404] :=
  quick_ok h (v := 891723) (errs := [(859355723,31135),(337679909,51655),(601328418,35382),(2896071693,28878),(3325906229,102643),(149005803,120644)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1545751 (h : RowsOK allRows) : hits 1545751 [400152849] :=
  quick_ok h (v := 653148) (errs := [(2880653349,41694),(2801390193,672979)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2191159 (h : RowsOK allRows) : hits 2191159 [703585869] :=
  quick_ok h (v := 1287917) (errs := [(168943073,57067),(1484528768,172220)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2950307 (h : RowsOK allRows) : hits 2950307 [320047739] :=
  quick_ok h (v := 2273102) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4192477 (h : RowsOK allRows) : hits 4192477 [2019760244] :=
  quick_ok h (v := 2289179) (errs := [(1636888374,82554)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5745599 (h : RowsOK allRows) : hits 5745599 [1707097634,2188933758] :=
  quick_ok h (v := 1928784) (errs := [(2591125688,34208),(3299422749,1258626)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit9094993 (h : RowsOK allRows) : hits 9094993 [2893519664] :=
  quick_ok h (v := 3514126) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
