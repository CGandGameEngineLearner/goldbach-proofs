import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw805333 (h : RowsOK allRows) : hits 805333 [1609133918] :=
  stripes_ok (errs := [(213491829,290480),(974531514,33163),(1014798164,755754),(169506003,82160),(1316607684,134815)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1563973 (h : RowsOK allRows) : hits 1563973 [2055168378,3325803038] :=
  stripes_ok (errs := [(764015264,509948),(416124674,80780),(2782415823,63680),(3372033644,87800),(1832395628,73184)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2180993 (h : RowsOK allRows) : hits 2180993 [225340434] :=
  stripes_ok (errs := [(1723059219,407),(1111446998,77804)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3050093 (h : RowsOK allRows) : hits 3050093 [3175163493] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3812791 (h : RowsOK allRows) : hits 3812791 [3357974268] :=
  stripes_ok (errs := [(734748123,531140),(530776773,161923)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4850557 (h : RowsOK allRows) : hits 4850557 [3185913638] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5661941 (h : RowsOK allRows) : hits 5661941 [14954819] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6178309 (h : RowsOK allRows) : hits 6178309 [3377750283] :=
  stripes_ok (errs := [(964249589,764720)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6751793 (h : RowsOK allRows) : hits 6751793 [1716300278] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7479053 (h : RowsOK allRows) : hits 7479053 [3330000464] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
