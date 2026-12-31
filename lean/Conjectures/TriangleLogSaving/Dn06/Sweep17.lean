import Conjectures.TriangleLogSaving.Dn06.Sieve

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1184473 (h : RowsOK allRows) : hits 1184473 [3264795903] :=
  sweep_ok (errs := [(2734151999,43063),(500844143,65420),(1065837764,238004)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1193683 (h : RowsOK allRows) : hits 1193683 [2173507683,2778704964] :=
  sweep_ok (errs := [(1834538069,35419)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2080961 (h : RowsOK allRows) : hits 2080961 [1142085473] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2884639 (h : RowsOK allRows) : hits 2884639 [3358505504] :=
  sweep_ok (errs := [(1558490768,34159),(1112860023,109506)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3598643 (h : RowsOK allRows) : hits 3598643 [3317519504] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4264063 (h : RowsOK allRows) : hits 4264063 [3092398733] :=
  sweep_ok (errs := [(1307582133,1335955)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5378993 (h : RowsOK allRows) : hits 5378993 [83239559] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6078851 (h : RowsOK allRows) : hits 6078851 [3355266528] :=
  sweep_ok (errs := [(1491535344,135188)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6394433 (h : RowsOK allRows) : hits 6394433 [1815349643] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7131049 (h : RowsOK allRows) : hits 7131049 [3364446003] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw8030773 (h : RowsOK allRows) : hits 8030773 [525098054,2773714494] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
