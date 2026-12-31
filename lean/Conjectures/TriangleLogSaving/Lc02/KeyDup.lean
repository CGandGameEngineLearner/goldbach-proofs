import Conjectures.TriangleLogSaving.Lc02.FastDup
import Conjectures.TriangleLogSaving.Lc02.ColData

namespace LC02

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem every_key :
    (((L_0.map Prod.fst ++ R_0.map Prod.fst) ++ F_0.map Prod.fst) ++
      (((L_1.map Prod.fst ++ R_1.map Prod.fst) ++ F_1.map Prod.fst) ++
      (((L_2.map Prod.fst ++ R_2.map Prod.fst) ++ F_2.map Prod.fst) ++
      (((L_3.map Prod.fst ++ R_3.map Prod.fst) ++ F_3.map Prod.fst) ++
      (((L_4.map Prod.fst ++ R_4.map Prod.fst) ++ F_4.map Prod.fst) ++
      (((L_5.map Prod.fst ++ R_5.map Prod.fst) ++ F_5.map Prod.fst) ++
      (((L_6.map Prod.fst ++ R_6.map Prod.fst) ++ F_6.map Prod.fst) ++
      (((L_7.map Prod.fst ++ R_7.map Prod.fst) ++ F_7.map Prod.fst) ++
      (((L_8.map Prod.fst ++ R_8.map Prod.fst) ++ F_8.map Prod.fst) ++
      (((L_9.map Prod.fst ++ R_9.map Prod.fst) ++ F_9.map Prod.fst) ++
      (((L_10.map Prod.fst ++ R_10.map Prod.fst) ++ F_10.map Prod.fst) ++
      (((L_11.map Prod.fst ++ R_11.map Prod.fst) ++ F_11.map Prod.fst) ++
      [])))))))))))).Nodup := by
  apply fastNodup_ok
  decide +kernel

end LC02
