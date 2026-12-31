import Conjectures.TriangleLogSaving.Dn06.Sieve

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1066111 (h : RowsOK allRows) : hits 1066111 [3010070663] :=
  sweep_ok (errs := [(1501058918,92984),(3068242088,103)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1477639 (h : RowsOK allRows) : hits 1477639 [3153671409] :=
  sweep_ok (errs := [(3330988089,46363),(2681270568,134886)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1958731 (h : RowsOK allRows) : hits 1958731 [203821868,1996060733] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2515603 (h : RowsOK allRows) : hits 2515603 [220326293] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3708967 (h : RowsOK allRows) : hits 3708967 [3261487878] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4707713 (h : RowsOK allRows) : hits 4707713 [3241795548] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5070707 (h : RowsOK allRows) : hits 5070707 [498966029,911039973] :=
  sweep_ok (errs := [(228356543,85819),(1445326223,33416)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5837719 (h : RowsOK allRows) : hits 5837719 [730775784] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6430927 (h : RowsOK allRows) : hits 6430927 [3332480478] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7170851 (h : RowsOK allRows) : hits 7170851 [3345854118] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7929217 (h : RowsOK allRows) : hits 7929217 [687616809] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
