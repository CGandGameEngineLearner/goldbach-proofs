import Conjectures.TriangleLogSaving.Dn06.Sieve

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1079297 (h : RowsOK allRows) : hits 1079297 [3051017279] :=
  sweep_ok (errs := [(926960783,261),(2400201188,198175),(3315445044,166494),(1882562834,1277287)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1430063 (h : RowsOK allRows) : hits 1430063 [1859073864] :=
  sweep_ok (errs := [(3060326784,99440)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2003971 (h : RowsOK allRows) : hits 2003971 [3332341199] :=
  sweep_ok (errs := [(1488813018,1082024),(1102171754,577554)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2489183 (h : RowsOK allRows) : hits 2489183 [3321543783] :=
  sweep_ok (errs := [(2643364043,144114),(1207666434,28508),(1277363558,691820)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3763327 (h : RowsOK allRows) : hits 3763327 [2235208658] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4388689 (h : RowsOK allRows) : hits 4388689 [1017081863] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5340443 (h : RowsOK allRows) : hits 5340443 [225340434,3156718763] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6038129 (h : RowsOK allRows) : hits 6038129 [2798359958,2828550603] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6415051 (h : RowsOK allRows) : hits 6415051 [3248133978] :=
  sweep_ok (errs := [(2783246963,34926)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7164757 (h : RowsOK allRows) : hits 7164757 [3047093543] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7993963 (h : RowsOK allRows) : hits 7993963 [203358509] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
