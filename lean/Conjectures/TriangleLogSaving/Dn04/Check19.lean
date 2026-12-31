import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit102953 (h : RowsOK allRows) : hits 102953 [305959523,1282159869,1680821688,2647110743,2662918158,2792405229,3220408653] :=
  quick_ok h (v := 90347) (errs := [(758287658,45296),(601125774,64399),(517733844,1048794),(1691398044,34099),(2913093948,26346),(2463545544,76134),(2980528163,88782),(2441775114,178),(2921686394,45642),(76224033,106423),(3280711308,57858),(2930801864,371022),(2476058463,114),(2176465233,392444),(940205609,450895),(3144738198,224),(338389718,26682),(2193088013,912739),(1739065283,45440),(2557232774,27366),(660838514,119694),(1762594173,125322),(402941249,1094588),(171605858,50335)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit347041 (h : RowsOK allRows) : hits 347041 [1195186893,1395903539] :=
  quick_ok h (v := 136586) (errs := [(1349053004,426715),(311967548,78223),(1109594714,249294),(2828361839,55664),(702388673,27895),(1777238124,127664),(168292574,197828),(3388833054,32875),(1904885738,88880),(1103221028,458000)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit433229 (h : RowsOK allRows) : hits 433229 [1023471873,3048108399] :=
  quick_ok h (v := 3044) (errs := [(1976575673,185827),(1733258384,114),(3054331014,33438)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit709673 (h : RowsOK allRows) : hits 709673 [2890163799] :=
  quick_ok h (v := 517142) (errs := [(3115839813,48703),(2511747138,36908),(632533034,65334),(52730193,230767),(691048124,29514)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit821329 (h : RowsOK allRows) : hits 821329 [1672203323] :=
  quick_ok h (v := 545939) (errs := [(563409173,26959),(1936185669,418928),(2125091339,131226)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1178269 (h : RowsOK allRows) : hits 1178269 [601773554] :=
  quick_ok h (v := 364153) (errs := [(2164158248,200479),(1739089569,30920)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1846171 (h : RowsOK allRows) : hits 1846171 [895551479] :=
  quick_ok h (v := 1160020) (errs := [(3381711198,267475)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2383811 (h : RowsOK allRows) : hits 2383811 [3396996878] :=
  quick_ok h (v := 2156702) (errs := [(1488295359,312726),(3212712339,181760)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3269789 (h : RowsOK allRows) : hits 3269789 [3151663743] :=
  quick_ok h (v := 2051485) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4663501 (h : RowsOK allRows) : hits 4663501 [85596884,1751981088] :=
  quick_ok h (v := 2795150) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit6168353 (h : RowsOK allRows) : hits 6168353 [1631215703] :=
  quick_ok h (v := 58130) (errs := [(39780629,1172659),(89127453,129668)]) (by decide) (by decide) (by decide +kernel)

end JD4
end
