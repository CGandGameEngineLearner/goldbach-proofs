import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw371939 (h : RowsOK allRows) : hits 371939 [1264338824] :=
  stripes_ok (errs := [(27641649,171714),(1214127059,35058),(2809745369,56059),(137135439,159006),(996314529,58326),(2134819808,32587),(2772095039,29840)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3871103 (h : RowsOK allRows) : hits 3871103 [1366380794] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4885493 (h : RowsOK allRows) : hits 4885493 [2903966373] :=
  stripes_ok (errs := [(1268783819,860322)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5788001 (h : RowsOK allRows) : hits 5788001 [3159014084] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6240011 (h : RowsOK allRows) : hits 6240011 [9203339] :=
  stripes_ok (errs := [(1725206364,57522)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6801607 (h : RowsOK allRows) : hits 6801607 [585049598] :=
  stripes_ok (errs := [(977102814,115424)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7655027 (h : RowsOK allRows) : hits 7655027 [3064742238] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
