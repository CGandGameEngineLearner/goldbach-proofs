import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw629767 (h : RowsOK allRows) : hits 629767 [1233573194] :=
  stripes_ok (errs := [(2176493204,32502),(2261352938,122874),(2639213138,37303)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1933979 (h : RowsOK allRows) : hits 1933979 [1948528743,2617865213] :=
  stripes_ok (errs := [(869727933,178734)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2486831 (h : RowsOK allRows) : hits 2486831 [3190601234] :=
  stripes_ok (errs := [(2146132214,108894),(1630863519,763988)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3474049 (h : RowsOK allRows) : hits 3474049 [3008802858] :=
  stripes_ok (errs := [(310619244,90644)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4764691 (h : RowsOK allRows) : hits 4764691 [3235019] :=
  stripes_ok (errs := [(1746142514,54258)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5002463 (h : RowsOK allRows) : hits 5002463 [203821868,539054579] :=
  stripes_ok (errs := [(3305348928,32395)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5839931 (h : RowsOK allRows) : hits 5839931 [3189075698] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6632519 (h : RowsOK allRows) : hits 6632519 [19863744] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6949697 (h : RowsOK allRows) : hits 6949697 [58128879] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw8227321 (h : RowsOK allRows) : hits 8227321 [2649116433] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
