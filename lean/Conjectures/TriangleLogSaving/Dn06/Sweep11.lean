import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw745873 (h : RowsOK allRows) : hits 745873 [2778704964] :=
  stripes_ok (errs := [(763184244,308478),(3191000859,59155),(110717243,74274)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1734011 (h : RowsOK allRows) : hits 1734011 [1859073864,1996060733] :=
  stripes_ok (errs := [(2750043798,327788)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2263931 (h : RowsOK allRows) : hits 2263931 [2872912469] :=
  stripes_ok (errs := [(865466994,124734),(335376479,45355),(651996158,104947)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3119737 (h : RowsOK allRows) : hits 3119737 [2163926244] :=
  stripes_ok (errs := [(1250924868,161923),(1821836739,88555)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3829729 (h : RowsOK allRows) : hits 3829729 [498966029] :=
  stripes_ok (errs := [(2461518288,1199527)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4868819 (h : RowsOK allRows) : hits 4868819 [3022737023] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5757449 (h : RowsOK allRows) : hits 5757449 [2214843783,2617865213] :=
  stripes_ok (errs := [(1067813369,34494)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6198601 (h : RowsOK allRows) : hits 6198601 [3297053373] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6768269 (h : RowsOK allRows) : hits 6768269 [3224766368] :=
  stripes_ok (errs := [(1837271223,69295)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7582541 (h : RowsOK allRows) : hits 7582541 [3053439303] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
