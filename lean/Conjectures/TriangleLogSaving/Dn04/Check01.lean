import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit34883 (h : RowsOK allRows) : hits 34883 [88343229,102835304,500517134,753244469,867559683,895551479,1029083603,1140604554,2063713383,2202094244,2341366433,2672754933,2678247194,2813260034,2907723198,3224514974,3395616089] :=
  quick_ok h (v := 26430) (errs := [(2172025098,154218),(470765558,127615),(409053908,237738),(935825714,524658),(2233752378,103),(2896424729,1152283),(3009232728,186),(1603153134,61927),(3368391719,559578),(2755164209,180536),(3088227093,26708),(2078348613,144366),(2317192514,141222),(1306593498,115268),(2843259414,61807),(507811304,95336),(3295691924,82338),(780018983,28074),(3150857708,101923),(1286535773,34016),(2564703029,43063),(2594718039,1104186),(228414104,33114),(624494939,64986),(828068504,141380),(3167585918,763494),(361492749,1135016),(1509089313,30679),(3177961799,175868),(2174990153,90966),(1092814844,47516),(2460561644,82339),(200279153,65960),(3396852624,26383),(2986612914,89274),(681179814,227),(3263219474,103),(3284180534,775159),(2783054979,175255),(667606704,83804),(564108843,129523),(2193912369,80503),(2535924554,396224),(1945339734,958579),(175581989,174162),(2234694219,43484),(1428493953,274243),(363570099,83479),(1993598553,41300),(3330369249,102),(933329768,39824),(259967589,57066),(925147893,234980),(1742789783,66428),(731950209,694362),(2740672134,120895),(3123179859,26684),(1725433679,71178)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit946607 (h : RowsOK allRows) : hits 946607 [2564879324] :=
  quick_ok h (v := 767152) (errs := [(1519910163,34448),(1037571413,70987),(1662332033,1061096),(2465485589,92154)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1370407 (h : RowsOK allRows) : hits 1370407 [524775633] :=
  quick_ok h (v := 369047) (errs := [(2396319174,77467),(967417094,418604),(1552580883,226)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2024249 (h : RowsOK allRows) : hits 2024249 [661374968] :=
  quick_ok h (v := 362046) (errs := [(2197779959,631363)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2692199 (h : RowsOK allRows) : hits 2692199 [329018669] :=
  quick_ok h (v := 1374429) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3919219 (h : RowsOK allRows) : hits 3919219 [3148168503] :=
  quick_ok h (v := 2107869) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5244011 (h : RowsOK allRows) : hits 5244011 [1559894403] :=
  quick_ok h (v := 5037778) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit7186679 (h : RowsOK allRows) : hits 7186679 [1147531149] :=
  quick_ok h (v := 4552042) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
