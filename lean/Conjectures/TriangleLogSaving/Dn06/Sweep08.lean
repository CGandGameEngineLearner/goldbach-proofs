import Conjectures.TriangleLogSaving.Dn06.Chunks

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw587149 (h : RowsOK allRows) : hits 587149 [54241359] :=
  stripes_ok (errs := [(432952464,250),(1047110318,173203),(301137449,121783),(527189814,70807),(720948984,570055),(1780752929,236059),(1980383589,450223),(3075416474,62562),(1214447654,140),(1255548084,54547),(2130400094,47622)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2161639 (h : RowsOK allRows) : hits 2161639 [82988819] :=
  stripes_ok (errs := [(3018615969,75234),(2689925453,1407426)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw2891281 (h : RowsOK allRows) : hits 2891281 [62360799] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw3631487 (h : RowsOK allRows) : hits 3631487 [3311440304] :=
  stripes_ok (errs := [(3318703278,270078),(834209289,472723)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw4252841 (h : RowsOK allRows) : hits 4252841 [159432719] :=
  stripes_ok (errs := [(133370454,176839),(2191745498,28760)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5418013 (h : RowsOK allRows) : hits 5418013 [1445576904,2981290554] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw5994817 (h : RowsOK allRows) : hits 5994817 [2967646778] :=
  stripes_ok (errs := [(154480974,358999)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw6455833 (h : RowsOK allRows) : hits 6455833 [222796833,687616809] :=
  stripes_ok (errs := [(493307238,57680),(912936383,62995)]) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7161787 (h : RowsOK allRows) : hits 7161787 [1798644419,2872912469] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem sw7660729 (h : RowsOK allRows) : hits 7660729 [69280124] :=
  stripes_ok (errs := []) h (by decide) (by decide +kernel)

end JDN
end
