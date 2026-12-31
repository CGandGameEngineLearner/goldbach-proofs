import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit97301 (h : RowsOK allRows) : hits 97301 [1513584534,1927016483,2209000913,2374211879,2828321778] :=
  quick_ok h (v := 31750) (errs := [(2839216424,73182),(1366860758,133374),(312117918,94027),(3358706463,167082),(2451861143,652820),(2790374388,612618),(655198178,188886),(1038171848,577087),(1423486874,57860),(310755704,43160),(1382617388,138),(2571732909,426774),(2073266018,184062),(1874963514,29419),(2145849498,53600),(747728363,31640),(934455114,439),(3152036073,70842),(1748374913,115856),(1902204728,146839)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit316177 (h : RowsOK allRows) : hits 316177 [364674639] :=
  quick_ok h (v := 136631) (errs := [(2478950238,27296),(678306668,80023),(1874404259,542274),(3334193468,576355),(228718529,45138),(140836878,1057362),(2884620884,34806)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit432161 (h : RowsOK allRows) : hits 432161 [281649788] :=
  quick_ok h (v := 123748) (errs := [(1590123843,29624),(2919992693,54618),(1270324703,302539),(3058716374,52160)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit687061 (h : RowsOK allRows) : hits 687061 [1432294238,2995358013] :=
  quick_ok h (v := 679488) (errs := [(1316231103,36438),(1494866963,33908),(980258274,32083),(1896797648,153222),(1150599228,27115)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit821063 (h : RowsOK allRows) : hits 821063 [2151627398] :=
  quick_ok h (v := 786148) (errs := [(2403153419,51223),(139482728,193939),(2181736569,114),(1767369914,475)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1173397 (h : RowsOK allRows) : hits 1173397 [1665821463] :=
  quick_ok h (v := 187048) (errs := [(1352454033,82376)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1831187 (h : RowsOK allRows) : hits 1831187 [2055158954,3375649134] :=
  quick_ok h (v := 287636) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2379383 (h : RowsOK allRows) : hits 2379383 [3184107264] :=
  quick_ok h (v := 2366151) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3226777 (h : RowsOK allRows) : hits 3226777 [3399679169] :=
  quick_ok h (v := 1890829) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4605917 (h : RowsOK allRows) : hits 4605917 [1875512574] :=
  quick_ok h (v := 2688242) (errs := [(2290045104,63836)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit6156343 (h : RowsOK allRows) : hits 6156343 [681463218,3364060949] :=
  quick_ok h (v := 1499212) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
