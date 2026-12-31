import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw499033 (h : RowsOK allRows) : hits 499033 [1264338824,3345347264] :=
  stripes_ok (errs := [(1854694863,123260)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2301251 (h : RowsOK allRows) : hits 2301251 [3211616823] :=
  stripes_ok (errs := [(442433598,27978)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3205597 (h : RowsOK allRows) : hits 3205597 [3197076444] :=
  stripes_ok (errs := [(2524806209,212947)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4142863 (h : RowsOK allRows) : hits 4142863 [217410804] :=
  stripes_ok (errs := [(281059994,261764)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4958761 (h : RowsOK allRows) : hits 4958761 [3368612238] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5805061 (h : RowsOK allRows) : hits 5805061 [3207121754] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6304699 (h : RowsOK allRows) : hits 6304699 [1153751958] :=
  stripes_ok (errs := [(75934283,1034239),(674594834,54176)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6841379 (h : RowsOK allRows) : hits 6841379 [122074019] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw8172707 (h : RowsOK allRows) : hits 8172707 [669345324] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
