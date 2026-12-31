import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw327737 (h : RowsOK allRows) : hits 327737 [840213689] :=
  stripes_ok (errs := [(368908799,135067),(615367023,280543),(1122703899,334002),(1805717349,256004),(202765224,80648)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5478509 (h : RowsOK allRows) : hits 5478509 [1591531778] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6153041 (h : RowsOK allRows) : hits 6153041 [44183129] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6703111 (h : RowsOK allRows) : hits 6703111 [3228978638] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7228321 (h : RowsOK allRows) : hits 7228321 [3050054123] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw9066803 (h : RowsOK allRows) : hits 9066803 [3084653303] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
