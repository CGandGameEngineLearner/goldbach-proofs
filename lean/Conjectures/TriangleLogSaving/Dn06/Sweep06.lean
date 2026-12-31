import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw469037 (h : RowsOK allRows) : hits 469037 [3079804334,3319951278] :=
  stripes_ok (errs := [(1671286223,60667),(547077848,594139),(1866478929,87294)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2857531 (h : RowsOK allRows) : hits 2857531 [1725799983] :=
  stripes_ok (errs := [(3195167498,697436)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3318373 (h : RowsOK allRows) : hits 3318373 [3263035388] :=
  stripes_ok (errs := [(2093300963,247220)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4209497 (h : RowsOK allRows) : hits 4209497 [2711402969] :=
  stripes_ok (errs := [(697942518,69727)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5347817 (h : RowsOK allRows) : hits 5347817 [1527748278,2864702528] :=
  stripes_ok (errs := [(1238958443,1016960)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6101027 (h : RowsOK allRows) : hits 6101027 [6984044] :=
  stripes_ok (errs := [(577477539,297836)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6347567 (h : RowsOK allRows) : hits 6347567 [41772539] :=
  stripes_ok (errs := [(1700457644,478939)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7198561 (h : RowsOK allRows) : hits 7198561 [2159794649,2711402969] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7921621 (h : RowsOK allRows) : hits 7921621 [282180278,836693748] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
