import Conjectures.TriangleLogSaving.Dn06.Sieve

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1025153 (h : RowsOK allRows) : hits 1025153 [1382670629] :=
  sweep_ok (errs := [(1181193584,39488),(2860394198,282860),(3169990404,38948),(2476747928,29419),(2897060658,32587),(2833262124,40254)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw1506499 (h : RowsOK allRows) : hits 1506499 [1733160758,3352647183] :=
  sweep_ok (errs := [(819476649,67567),(3095796638,31074),(1475564498,137408)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2049119 (h : RowsOK allRows) : hits 2049119 [3383758088] :=
  sweep_ok (errs := [(3363266898,244508),(2546484554,56095)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2655799 (h : RowsOK allRows) : hits 2655799 [2773714494] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3467803 (h : RowsOK allRows) : hits 3467803 [2864702528] :=
  sweep_ok (errs := [(2888794118,91580)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4340131 (h : RowsOK allRows) : hits 4340131 [2055168378] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5447543 (h : RowsOK allRows) : hits 5447543 [3160602128] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5934197 (h : RowsOK allRows) : hits 5934197 [7171869] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6614197 (h : RowsOK allRows) : hits 6614197 [3067331783] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6862087 (h : RowsOK allRows) : hits 6862087 [10261809] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw8605601 (h : RowsOK allRows) : hits 8605601 [2664937868] :=
  sweep_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
