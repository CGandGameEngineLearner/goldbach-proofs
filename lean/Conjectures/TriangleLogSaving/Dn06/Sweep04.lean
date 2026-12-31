import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw380287 (h : RowsOK allRows) : hits 380287 [2981290554,3051017279] :=
  stripes_ok (errs := [(1623665964,54356),(1679568153,221406),(3300731634,144043),(476787474,69295),(545999708,29622),(2034823313,37375),(2212797629,586663),(3130877549,98034)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3798349 (h : RowsOK allRows) : hits 3798349 [2413323453] :=
  stripes_ok (errs := [(2284279568,138127),(2592045818,901434),(3233966799,175614)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4839817 (h : RowsOK allRows) : hits 4839817 [278922509] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5523599 (h : RowsOK allRows) : hits 5523599 [3277756473] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6170317 (h : RowsOK allRows) : hits 6170317 [1014284] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6721367 (h : RowsOK allRows) : hits 6721367 [57592589] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7475641 (h : RowsOK allRows) : hits 7475641 [7313324] :=
  stripes_ok (errs := [(597888963,77804)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw9173209 (h : RowsOK allRows) : hits 9173209 [3379478478] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
