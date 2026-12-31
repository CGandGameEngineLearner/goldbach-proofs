import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw690787 (h : RowsOK allRows) : hits 690787 [3294056108] :=
  stripes_ok (errs := [(1037254979,267188),(3216996339,97376)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1760779 (h : RowsOK allRows) : hits 1760779 [33265824] :=
  stripes_ok (errs := [(120862793,34746),(154317594,78762)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2349803 (h : RowsOK allRows) : hits 2349803 [673780349] :=
  stripes_ok (errs := [(1660697609,963907),(1903050569,27894)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3233903 (h : RowsOK allRows) : hits 3233903 [3300103413] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3999439 (h : RowsOK allRows) : hits 3999439 [175428314] :=
  stripes_ok (errs := [(924049814,57715)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4968283 (h : RowsOK allRows) : hits 4968283 [3313217598] :=
  stripes_ok (errs := [(1385523794,313808)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5812559 (h : RowsOK allRows) : hits 5812559 [3381602418] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6512747 (h : RowsOK allRows) : hits 6512747 [3388407573] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6953249 (h : RowsOK allRows) : hits 6953249 [1798383864] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw8562643 (h : RowsOK allRows) : hits 8562643 [1948528743] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
