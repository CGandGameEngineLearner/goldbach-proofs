import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw410317 (h : RowsOK allRows) : hits 410317 [3105300153] :=
  stripes_ok (errs := [(202307378,58400),(431264264,71180),(2916554333,394123),(1336923348,684403),(2355740459,1029235),(2416057058,300607),(1574996673,466880),(1773179784,41766),(3332384384,36788)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3199837 (h : RowsOK allRows) : hits 3199837 [491228078] :=
  stripes_ok (errs := [(2314011189,35108)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3915047 (h : RowsOK allRows) : hits 3915047 [1991857494] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5178599 (h : RowsOK allRows) : hits 5178599 [1733160758] :=
  stripes_ok (errs := [(3300272204,933234)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5809633 (h : RowsOK allRows) : hits 5809633 [585049598,2299895934] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6348997 (h : RowsOK allRows) : hits 6348997 [21479084] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7012333 (h : RowsOK allRows) : hits 7012333 [11643084] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw8378231 (h : RowsOK allRows) : hits 8378231 [1298365833,3317519504] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
