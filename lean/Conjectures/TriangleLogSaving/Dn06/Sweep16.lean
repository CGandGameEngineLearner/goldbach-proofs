import Conjectures.TriangleLogSaving.Dn06.Sieve

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1152317 (h : RowsOK allRows) : hits 1152317 [585419214] :=
  sweep_ok (errs := [(1147623069,34447),(2144377274,131178)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1398451 (h : RowsOK allRows) : hits 1398451 [3320066904] :=
  sweep_ok (errs := [(1088139108,106962),(2946234429,41299)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1834831 (h : RowsOK allRows) : hits 1834831 [265449098] :=
  sweep_ok (errs := [(3072740528,606308)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2747021 (h : RowsOK allRows) : hits 2747021 [2400387953] :=
  sweep_ok (errs := [(2274839739,286087)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3381173 (h : RowsOK allRows) : hits 3381173 [3371545338] :=
  sweep_ok (errs := [(1470531074,51583)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4336523 (h : RowsOK allRows) : hits 4336523 [3079804334] :=
  sweep_ok (errs := [(1766057774,85940),(3353005283,293838)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5191723 (h : RowsOK allRows) : hits 5191723 [592611569] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6142837 (h : RowsOK allRows) : hits 6142837 [33770034] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6565411 (h : RowsOK allRows) : hits 6565411 [3140528928] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6928487 (h : RowsOK allRows) : hits 6928487 [5008434] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw8125081 (h : RowsOK allRows) : hits 8125081 [377476944,491228078] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
