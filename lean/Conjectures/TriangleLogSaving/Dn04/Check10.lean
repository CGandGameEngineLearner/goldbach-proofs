import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit60737 (h : RowsOK allRows) : hits 60737 [368643629,1162481514,1317178653,1375486173,1644125924,3184107264] :=
  quick_ok h (v := 40910) (errs := [(3021950064,102),(822657999,255896),(3350658708,106747),(3168437118,1202802),(1948423589,37040),(1500482919,1104704),(1315963913,104),(1779867824,94004),(78938729,118088),(1900259148,197059),(1392062079,95155),(3309357548,31568),(2947061343,253988),(381403694,122467),(1618611089,1198446),(2010668424,46219),(309739329,74839),(33193178,35036),(1584123063,30522),(3202935734,182815),(1524904488,43242),(2480474414,454218),(1901766983,132546),(717699168,270788),(653930613,137406),(1327984544,292074),(2230055763,154556),(805342659,1409358),(2013224673,667904),(2149756154,907206),(1292580168,36066),(2182564724,110276),(3199605789,174882)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit429551 (h : RowsOK allRows) : hits 429551 [1321543529] :=
  quick_ok h (v := 124288) (errs := [(1336577814,269058),(655858413,331494),(1657141794,357),(3040296014,213128)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit684217 (h : RowsOK allRows) : hits 684217 [3062463744,3300600398] :=
  quick_ok h (v := 330534) (errs := [(2559564249,586626),(1551712608,30140),(2389223354,206576),(130608468,170598),(2853792128,27582)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit813677 (h : RowsOK allRows) : hits 813677 [2792517464] :=
  quick_ok h (v := 22137) (errs := [(3296361983,61638)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1170583 (h : RowsOK allRows) : hits 1170583 [578741384,2500432799] :=
  quick_ok h (v := 969171) (errs := [(3372134778,139759),(752370024,498607)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1816187 (h : RowsOK allRows) : hits 1816187 [595632209] :=
  quick_ok h (v := 1800281) (errs := [(2360671334,537378),(420688979,34268)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2360203 (h : RowsOK allRows) : hits 2360203 [3255173768] :=
  quick_ok h (v := 1428304) (errs := [(415084989,1088322)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3165919 (h : RowsOK allRows) : hits 3165919 [107907149] :=
  quick_ok h (v := 1177705) (errs := [(772750139,78294),(3071207333,83275),(455207484,377239),(756920544,251095)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4549691 (h : RowsOK allRows) : hits 4549691 [1970046978] :=
  quick_ok h (v := 2570886) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit6080023 (h : RowsOK allRows) : hits 6080023 [305959523] :=
  quick_ok h (v := 6048236) (errs := [(1847136564,27727)]) (by decide) (by decide) (by decide +kernel)

end JD4
end
